// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-WING
//! Boot a WING bypass loader and check the two-block delay at the DAI pins.
use adsp2146x::{Adsp2146x, AudioClockPins, AudioPeer, Config, ExtAudioClock, FrameReq};
use sharc::Sharc;
use sharc_isa::target::Cpu;
use sharc_obj::Object;
use sharc_tools::board::{Board, Link};
use sim_core::{signal::AudioFrame, Ps, PS_PER_S};
use std::{cell::RefCell, rc::Rc};

const RATE: u64 = 48_000;
const BLOCK: usize = 16;
const FRAMES: usize = 32 * BLOCK;

// Lane order and populated slots from the stock-direction TDM16 board profile.
struct Pins {
    rx: &'static [u8],
    tx: &'static [u8],
    origin: Ps,
    output: Rc<RefCell<Vec<Vec<AudioFrame>>>>,
}

// TRLC-LINKS: REQ-TC-031
fn sample(frame: usize, lane: usize, slot: usize) -> u32 {
    let index = u32::try_from(frame * 128 + lane * 16 + slot + 1).unwrap();
    index.wrapping_mul(0x9e37_79b9)
}

impl AudioPeer for Pins {
    // TRLC-LINKS: REQ-TC-031
    fn rx(&mut self, pin: u8, req: FrameReq) -> AudioFrame {
        let lane = self.rx.iter().position(|&p| p == pin).expect("RX pin");
        assert_eq!((req.slots, req.slot_bits), (16, 32));
        let frame = ((req.at - self.origin) * RATE + PS_PER_S / 2) / PS_PER_S;
        // Frame sync precedes the MSB by one clock (HWR 11-27). Carry the
        // previous slot's low bit across slot and frame boundaries.
        let slots = (0..16)
            .map(|slot| {
                let i = frame as usize * 16 + slot;
                let prev = i.checked_sub(1).map_or(0, |j| sample(j / 16, lane, j % 16));
                (prev << 31) | (sample(frame as usize, lane, slot) >> 1)
            })
            .collect();
        AudioFrame {
            at: req.at,
            slots,
            slot_bits: 32,
        }
    }

    // TRLC-LINKS: REQ-TC-031
    fn tx(&mut self, pin: u8, frame: &AudioFrame) {
        let lane = self.tx.iter().position(|&p| p == pin).expect("TX pin");
        self.output.borrow_mut()[lane].push(frame.clone());
    }
}

// TRLC-LINKS: REQ-TC-070, REQ-TC-031, REQ-TC-1642
fn main() {
    let mut args = std::env::args().skip(1);
    let base = args.next().expect("image prefix without .elf/.ldr");
    let dsp = args.next().expect("DSP number");
    let (rx, tx, used): (&[u8], &[u8], usize) = match dsp.as_str() {
        "1" => (&[7, 13, 19, 2], &[1, 17, 16, 12, 15, 11, 6], 64),
        "2" => (&[17, 16, 12, 15, 11, 6, 2], &[7, 13, 19, 1], 50),
        "3" => (&[17, 16, 10, 12], &[20, 9], 32),
        "4" => (&[17, 16, 10, 12], &[20, 9], 16),
        _ => panic!("expected DSP 1..4"),
    };
    let obj = Object::parse(&std::fs::read(format!("{base}.elf")).unwrap()).unwrap();
    let symbol = |name: &str| {
        obj.symbols
            .iter()
            .find(|s| s.name == name)
            .unwrap_or_else(|| panic!("missing {name}"))
            .value
    };
    let armed = symbol("_wingSportArmed");
    let blocks = symbol("_wingAudioBlocks");
    let fault = symbol("_wingAudioFault");
    let irq = base.ends_with("-irq").then(|| symbol("_wingRxInterrupts"));
    let mut core = Sharc::new(98_304_000);
    core.set_cpu(Cpu::Adsp21489);
    let mut board = Board {
        chip: Adsp2146x::for_chip(
            adsp2146x::Chip::Adsp21489,
            Config {
                clkin_hz: 12_288_000,
                ..Config::default()
            },
        ),
        peers: Default::default(),
    };
    board
        .boot_spi(
            &mut core,
            &std::fs::read(format!("{base}.ldr")).unwrap(),
            10_000_000,
        )
        .unwrap();
    let start = core.core.emuclk;
    while core.read_dm32(armed) != Some(1) {
        core.step(&mut board).unwrap();
        assert!(
            core.core.emuclk - start < 500_000,
            "not armed at PC {:#x}",
            core.core.pc
        );
    }
    let origin = core.side.now() + 1_000_000;
    let output = Rc::new(RefCell::new(vec![Vec::new(); tx.len()]));
    board.peers.audio = Some(Box::new(Pins {
        rx,
        tx,
        origin,
        output: output.clone(),
    }));
    for (clk, fs) in [(8, 14), (4, 18)] {
        board.chip.set_audio_clock(
            AudioClockPins { fs, clk: Some(clk) },
            Some(ExtAudioClock::from_rate(origin, RATE, 512)),
            &mut Link(&mut core.side, &mut board.peers),
        );
    }
    let until = origin + (FRAMES + 3 * BLOCK - 1) as u64 * PS_PER_S / RATE;
    let exit = core.run(&mut board, 100_000_000, Some(until));
    println!(
        "DSP{dsp}: {} Hz, {:?}, blocks {:?}, fault {:?}, TX frames {:?}",
        core.side.clock.hz,
        exit.reason,
        core.read_dm32(blocks),
        core.read_dm32(fault),
        output.borrow().iter().map(Vec::len).collect::<Vec<_>>()
    );
    for log in board.chip.take_log() {
        assert!(!log.unimpl, "{log:?}");
    }
    assert_eq!(core.read_dm32(fault), Some(0));
    let completed = u32::try_from(FRAMES / BLOCK + 2).unwrap();
    assert_eq!(core.read_dm32(blocks), Some(completed));
    if let Some(addr) = irq {
        assert_eq!(core.read_dm32(addr), Some(completed), "SPORT0 interrupts");
        println!("{completed} SPORT0 interrupts");
    }
    for (lane, frames) in output.borrow().iter().enumerate() {
        assert!(frames.len() > FRAMES + 2 * BLOCK);
        for f in 0..FRAMES + 2 * BLOCK {
            for slot in 0..16 {
                let next = &frames[f + (slot + 1) / 16];
                let got = (frames[f].slots[slot] << 1) | (next.slots[(slot + 1) % 16] >> 31);
                let want = if f < 2 * BLOCK || 16 * lane + slot >= used {
                    0
                } else {
                    sample(f - 2 * BLOCK, lane, slot)
                };
                assert_eq!(got, want, "DSP{dsp} frame {f} lane {lane} slot {slot}");
            }
        }
    }
    println!("{} bypass words matched", FRAMES * tx.len() * 16);
    // Stall the core at callback entry for a block while DMA keeps running.
    // The post-render check must release the pins before publishing any data.
    let callback = symbol("_wingAudioProcess");
    core.breakpoints.insert(callback);
    let stop = core.run(&mut board, 100_000, None);
    assert_eq!(stop.reason, sharc::Stop::Breakpoint(callback));
    core.breakpoints.remove(&callback);
    let resume = core.side.now() + BLOCK as u64 * PS_PER_S / RATE;
    core.side.cycles = core.side.cycles_at(resume);
    board
        .chip
        .run_until(core.side.now(), &mut Link(&mut core.side, &mut board.peers));
    core.run(&mut board, 50_000, None);
    assert_eq!(core.read_dm32(fault), Some(1));
    assert_eq!(core.read_dm32(blocks), Some(completed));
    for &pin in tx {
        assert!(!board.chip.sru_pin_driven(adsp2146x::Port::Dai, pin.into()));
    }
    println!("overrun: TX disabled");
}
