#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-or-later
# ENGMODEL-OWNER-UNIT: FU-TC-WING
"""Build the four offline WING bypass images from a pinned OpenAudioDSP tree."""
import argparse
import hashlib
import os
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
BIN = HERE.parents[1] / 'target/release'
REV = 'c9ae6824ff52d99168b0b8c5ead3dbbc5b65aba7'


# TRLC-LINKS: REQ-TC-1642
def port_registers(p):
    bank = 'R' if p % 2 else 'T'
    names = ((f'SPCTL{p}', f'CONTROL_ADDR({p})'),
             (f'SPMCTL{p}', f'TDM_ADDR({p})'),
             (f'M{bank}{p}CS0', f'SELECT_ADDR({p},0)'),
             (f'M{bank}{p}CCS0', f'COMPAND_ADDR({p},0)'),
             (f'CPSP{p}A', f'CHAIN_ADDR({p},0)'),
             (f'CPSP{p}B', f'CHAIN_ADDR({p},1)'))
    return [f'#define p{name} SHARC21489_REG(SHARC21489_{addr})' for name, addr in names]


# TRLC-LINKS: REQ-TC-1642
def port_routes(p):
    routes = [f'#define CONNECT_SPORT{p}_{signal}_I(s) SHARC21489_{dest}_FROM_PIN({p}, PIN_##s)'
              for signal, dest in (('CLK', 'CLOCK'), ('FS', 'FRAME'))]
    for channel, ab in enumerate('AB'):
        routes.append(f'#define CONNECT_SPORT{p}_D{ab}_I(s) '
                      f'SHARC21489_DATA_FROM_PIN({p}, {channel}, PIN_##s)')
        routes.append(f'#define SOURCE_SPORT{p}_D{ab}_O SHARC21489_SERIAL_SOURCE({p},{channel})')
    return routes


# TRLC-LINKS: REQ-TC-1642
def pin_routes(pin):
    # The board macros use padded tokens, including 08 and 09.
    return [f'#define PIN_DAI_PB{pin:02}_O {pin}u',
            f'#define CONNECT_PBEN{pin:02}_I(s) SHARC21489_PIN_DRIVE({pin}u, LEVEL_##s)',
            f'#define CONNECT_DAI_PB{pin:02}_I(s) '
            f'SHARC21489_ROUTE(SHARC21489_PIN_ADDR({pin}u), '
            f'SHARC21489_PIN_SHIFT({pin}u), 7u, SOURCE_##s)']


# TRLC-LINKS: REQ-TC-1642
def adapters(directory):
    # These are application spellings. All register facts and volatile field
    # updates come from the public-manual implementation in sharc21489_io.h.
    regs = ['#include "sharc21489_io.h"']
    routes = ['#define SRU(src,dst) CONNECT_##dst(src)',
              '#define LEVEL_LOW 0u', '#define LEVEL_HIGH 1u']
    for p in range(8):
        regs += port_registers(p)
        routes += port_routes(p)
    for pin in range(1, 21):
        routes += pin_routes(pin)
    for name, field in dict(NCH15='SLOT_COUNT(16)', MFD1='FRAME_DELAY(1)', MCEA='TDM_A',
                            MCEB='TDM_B', SLEN32='WORD_BITS(32)', FSR='FRAME_REQUIRED',
                            SDEN_A='DMA_A', SCHEN_A='CHAIN_A', SDEN_B='DMA_B',
                            SCHEN_B='CHAIN_B', SPTRAN='TRANSMIT').items():
        regs.append(f'#define {name} SHARC21489_{field}')
    (directory / 'processor_include.h').write_text('\n'.join(regs) + '\n')
    (directory / 'sru.h').write_text('\n'.join(routes) + '\n')


# TRLC-LINKS: REQ-TC-1642
def specialize_ring(source):
    # cfront has no VLAs. Each of the only two calls passes a compile-time
    # lane count, so specialize the two parameter strides, not the loop body.
    start = source.index('static void makeRing(')
    end = source.index('static void configureSport(', start)
    ring = source[start:end]
    copies = []
    for direction in ('RX', 'TX'):
        lanes = f'WING_{direction}_LANES'
        copies.append(ring.replace('makeRing(', f'makeRing{direction}(')
                      .replace('[lanes]', f'[{lanes}]'))
        source = source.replace(f'makeRing({lanes},', f'makeRing{direction}({lanes},')
    return source[:start] + ''.join(copies) + source[end:]


# TRLC-LINKS: REQ-TC-1642
def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('repo', type=Path, help='OpenAudioDSP git checkout')
    parser.add_argument('out', type=Path, help='new output directory')
    args = parser.parse_args()
    out = args.out.resolve()
    if out.exists():
        parser.error(f'{out} already exists')
    out.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        work = Path(tmp)
        stage = work / 'images'
        stage.mkdir()
        for name in ('audio.cpp', 'audio.h', 'profile.h', 'sport.c', 'dsp_board_profile.json'):
            data = subprocess.check_output(['git', '-C', args.repo, 'show', f'{REV}:targets/wing/{name}'])
            if name == 'sport.c':
                data = specialize_ring(data.decode()).encode()
            ((stage if name.endswith('.json') else work) / name).write_bytes(data)
        adapters(work)
        env = dict(os.environ, SHARC_CC=str(BIN / 'sharc-cc'))
        for dsp in range(1, 5):
            stem = f'dsp{dsp}'
            subprocess.run([HERE.parent / 'sharc-cxx/sharc-cxx', '-mcpu=adsp-21489', '-O2',
                            '-fno-inline-functions',
                            '-DNDEBUG', f'-DWING_DSP={dsp}', '-I.', f'-I{HERE}',
                            f'-I{HERE.parent}/sharc-cxx/include',
                            'audio.cpp', 'sport.c', '-Map', stage / f'{stem}.map',
                            '-o', stage / f'{stem}.elf'], cwd=work, env=env, check=True)
            subprocess.run([BIN / 'sharc-ldr', 'build', f'{stem}.elf', '-o', f'{stem}.ldr'],
                           cwd=stage, check=True)
            subprocess.run([BIN / 'sharc-ldr', 'walk', f'{stem}.ldr'], cwd=stage,
                           stdout=subprocess.DEVNULL, check=True)
        (stage / 'source-revision.txt').write_text(REV + '\n')
        (stage / 'SHA256SUMS').write_text(''.join(
            f'{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.name}\n' for p in sorted(stage.iterdir())))
        stage.rename(out)


if __name__ == '__main__':
    main()
