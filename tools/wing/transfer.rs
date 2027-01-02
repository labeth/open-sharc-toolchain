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

// The DAI pins of one DSP's receive and transmit lanes, and the slots its bypass fills.
struct Lanes {
    rx: &'static [u8],
    tx: &'static [u8],
    used: usize,
}

// TRLC-LINKS: REQ-TC-1642
fn lanes(dsp: &str) -> Lanes {
    let (rx, tx, used): (&[u8], &[u8], usize) = match dsp {
        "1" => (&[7, 13, 19, 2], &[1, 17, 16, 12, 15, 11, 6], 64),
        "2" => (&[17, 16, 12, 15, 11, 6, 2], &[7, 13, 19, 1], 50),
        "3" => (&[17, 16, 10, 12], &[20, 9], 32),
        "4" => (&[17, 16, 10, 12], &[20, 9], 16),
        _ => panic!("expected DSP 1..4"),
    };
    Lanes { rx, tx, used }
}

// TRLC-LINKS: REQ-TC-1642
fn symbol(obj: &Object, name: &str) -> u32 {
    obj.symbols
        .iter()
        .find(|s| s.name == name)
        .unwrap_or_else(|| panic!("missing {name}"))
        .value
}

// A booted DSP on its board.
struct Rig {
    core: Sharc,
    board: Board,
}

impl Rig {
    // TRLC-LINKS: REQ-TC-070, REQ-TC-1642
    fn boot(loader: &[u8]) -> Self {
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
        board.boot_spi(&mut core, loader, 10_000_000).unwrap();
        Rig { core, board }
    }

    // TRLC-LINKS: REQ-TC-1642
    fn wait_armed(&mut self, armed: u32) {
        let start = self.core.core.emuclk;
        while self.core.read_dm32(armed) != Some(1) {
            self.core.step(&mut self.board).unwrap();
            assert!(
                self.core.core.emuclk - start < 500_000,
                "not armed at PC {:#x}",
                self.core.core.pc
            );
        }
    }

    // Connect the serial pins and both external audio clocks from `origin` on.
    // TRLC-LINKS: REQ-TC-031, REQ-TC-1642
    fn connect_audio(&mut self, pins: Pins) {
        let origin = pins.origin;
        self.board.peers.audio = Some(Box::new(pins));
        for (clk, fs) in [(8, 14), (4, 18)] {
            self.board.chip.set_audio_clock(
                AudioClockPins { fs, clk: Some(clk) },
                Some(ExtAudioClock::from_rate(origin, RATE, 512)),
                &mut Link(&mut self.core.side, &mut self.board.peers),
            );
        }
    }

    // TRLC-LINKS: REQ-TC-1642
    fn expect_supported(&mut self) {
        for log in self.board.chip.take_log() {
            assert!(!log.unimpl, "{log:?}");
        }
    }

    // TRLC-LINKS: REQ-TC-1642
    fn drives(&self, pin: u8) -> bool {
        let chip = &self.board.chip;
        chip.sru_pin_driven(adsp2146x::Port::Dai, pin.into())
    }

    // TRLC-LINKS: REQ-TC-1642
    fn expect(&self, addr: u32, value: u32, what: &str) {
        assert_eq!(self.core.read_dm32(addr), Some(value), "{what}");
    }

    // Stall the core at callback entry for a block while DMA keeps running.
    // TRLC-LINKS: REQ-TC-1642
    fn overrun(&mut self, callback: u32) {
        let (core, board) = (&mut self.core, &mut self.board);
        core.breakpoints.insert(callback);
        let stop = core.run(board, 100_000, None);
        assert_eq!(stop.reason, sharc::Stop::Breakpoint(callback));
        core.breakpoints.remove(&callback);
        let resume = core.side.now() + BLOCK as u64 * PS_PER_S / RATE;
        core.side.cycles = core.side.cycles_at(resume);
        board
            .chip
            .run_until(core.side.now(), &mut Link(&mut core.side, &mut board.peers));
        core.run(board, 50_000, None);
    }
}

// The word the bypass sends: the input two blocks earlier, 0 before that and in unused slots.
// TRLC-LINKS: REQ-TC-1642
fn expected(frame: usize, (lane, slot): (usize, usize), used: usize) -> u32 {
    if frame < 2 * BLOCK || 16 * lane + slot >= used {
        0
    } else {
        sample(frame - 2 * BLOCK, lane, slot)
    }
}

// TRLC-LINKS: REQ-TC-1642
fn check_lane(dsp: &str, (lane, frames): (usize, &[AudioFrame]), used: usize) {
    assert!(frames.len() > FRAMES + 2 * BLOCK);
    for f in 0..FRAMES + 2 * BLOCK {
        for slot in 0..16 {
            let next = &frames[f + (slot + 1) / 16];
            let got = (frames[f].slots[slot] << 1) | (next.slots[(slot + 1) % 16] >> 31);
            let want = expected(f, (lane, slot), used);
            assert_eq!(got, want, "DSP{dsp} frame {f} lane {lane} slot {slot}");
        }
    }
}

// TRLC-LINKS: REQ-TC-070, REQ-TC-031, REQ-TC-1642
fn main() {
    let mut args = std::env::args().skip(1);
    let base = args.next().expect("image prefix without .elf/.ldr");
    let dsp = args.next().expect("DSP number");
    let Lanes { rx, tx, used } = lanes(&dsp);
    let obj = Object::parse(&std::fs::read(format!("{base}.elf")).unwrap()).unwrap();
    let blocks = symbol(&obj, "_wingAudioBlocks");
    let fault = symbol(&obj, "_wingAudioFault");
    let irq = base
        .ends_with("-irq")
        .then(|| symbol(&obj, "_wingRxInterrupts"));
    let mut rig = Rig::boot(&std::fs::read(format!("{base}.ldr")).unwrap());
    rig.wait_armed(symbol(&obj, "_wingSportArmed"));
    let origin = rig.core.side.now() + 1_000_000;
    let output = Rc::new(RefCell::new(vec![Vec::new(); tx.len()]));
    rig.connect_audio(Pins {
        rx,
        tx,
        origin,
        output: output.clone(),
    });
    let until = origin + (FRAMES + 3 * BLOCK - 1) as u64 * PS_PER_S / RATE;
    let exit = rig.core.run(&mut rig.board, 100_000_000, Some(until));
    println!(
        "DSP{dsp}: {} Hz, {:?}, blocks {:?}, fault {:?}, TX frames {:?}",
        rig.core.side.clock.hz,
        exit.reason,
        rig.core.read_dm32(blocks),
        rig.core.read_dm32(fault),
        output.borrow().iter().map(Vec::len).collect::<Vec<_>>()
    );
    rig.expect_supported();
    rig.expect(fault, 0, "fault");
    let completed = u32::try_from(FRAMES / BLOCK + 2).unwrap();
    rig.expect(blocks, completed, "blocks");
    if let Some(addr) = irq {
        rig.expect(addr, completed, "SPORT0 interrupts");
        println!("{completed} SPORT0 interrupts");
    }
    for (lane, frames) in output.borrow().iter().enumerate() {
        check_lane(&dsp, (lane, frames), used);
    }
    println!("{} bypass words matched", FRAMES * tx.len() * 16);
    // The post-render check must release the pins before publishing any data.
    rig.overrun(symbol(&obj, "_wingAudioProcess"));
    rig.expect(fault, 1, "fault");
    rig.expect(blocks, completed, "blocks");
    assert!(!tx.iter().any(|&pin| rig.drives(pin)));
    println!("overrun: TX disabled");
}
