// ENGMODEL-OWNER-UNIT: FU-TC-LDR
//! External memory (DDR2) initialisation description for the boot stream.
//!
//! The values come from the user's DDR2 device and board (the ADSP-214xx HWR, "DDR2 DRAM
//! Controller (ADSP-2146x)", 4-70..4-90, and registers A-49..A-55, describe the fields); none
//! are built in. The loader turns the description into INIT_L32 blocks to the controller's IOP
//! registers at the start of the stream, in the order the HWR asks for: DDR2RRC (RDIV must be
//! written before the power-up sequence, 4-82), EPCTL bank selection (A-21), DDR2CTL1-5, and
//! last DDR2CTL0 with DDR2PSS set, which starts the automated power-up sequence (table 4-14).
//! The kernel waits for its completion (DDR2STAT0, table A-24) before the next block.
//!
//! Syntax (one statement per line, `#` comments):
//!
//! ```text
//! ddr2_banks 0                          # EPCTL BnSD for these banks (or: epctl 0xF1)
//! rdiv clock_mhz=200 trefi_us=7.8 tras=9 trp=3 trfc=26   # or: ddr2rrc 0x0340060C
//! ddr2ctl1 0x94523466
//! ddr2ctl2 0x422
//! ddr2ctl0 0x00018018                   # DDR2PSS (bit 15) is added
//! wait_mask 0x18D                       # optional override of the DDR2STAT0 check
//! wait_value 0x101
//! delay_words 128                       # stream words that cover the power-up time
//! ```
//!
//! The SPI host keeps sending while the controller powers up (HWR table 4-14: about
//! 1300 DDR2 clocks plus calibration), and SPI slave receive has no flow control. So after the
//! DDR2CTL0 write the loader sends `delay_words` padding words by DMA into internal memory
//! that a later block overwrites; the kernel then checks DDR2STAT0 before the next block.
//! Choose it from the host's word rate: words >= power-up time / word time.

use std::fmt;

pub const EPCTL: u32 = 0x1801;
pub const DDR2CTL: [u32; 6] = [0x1812, 0x1813, 0x1814, 0x1815, 0x1816, 0x1817];
pub const DDR2RRC: u32 = 0x181D;
/// EPCTL reset value (HWR appendix A register list).
pub const EPCTL_RESET: u32 = 0xF0;
/// DDR2CTL0.DDR2PSS: start the power-up sequence (HWR 4-84).
pub const DDR2PSS: u32 = 1 << 15;

#[derive(Clone, Debug, Default, PartialEq)]
pub struct ExtInit {
    /// Register writes in stream order.
    pub writes: Vec<(u32, u32)>,
    /// DDR2STAT0 completion check (mask, value) for the kernel, if overridden.
    pub wait: Option<(u32, u32)>,
    /// Padding words sent after the DDR2CTL0 write (see the module docs).
    pub delay_words: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExtError {
    pub line: usize,
    pub msg: String,
}
impl fmt::Display for ExtError {
    // TRLC-LINKS: REQ-TC-030
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "external init line {}: {}", self.line, self.msg)
    }
}
impl std::error::Error for ExtError {}

// TRLC-LINKS: REQ-TC-030
fn num(s: &str) -> Option<u32> {
    let s = s.replace('_', "");
    match s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        Some(h) => u32::from_str_radix(h, 16).ok(),
        None => s.parse().ok(),
    }
}

// TRLC-LINKS: REQ-TC-030
/// RDIV = DDR2_CLK x tREFI - (tRAS + tRP), rounded down (HWR 4-82).
pub fn rdiv((clock_mhz, trefi_us): (f64, f64), (tras, trp): (u32, u32)) -> Option<u32> {
    let v = (clock_mhz * trefi_us).floor() as i64 - (tras + trp) as i64;
    (0x001..=0x3FFF).contains(&v).then_some(v as u32)
}

// TRLC-LINKS: REQ-TC-030
/// `ddr2_banks n...`: the bank mask.
fn bank_mask(args: &[&str]) -> Result<u32, String> {
    let mut m = 0;
    for b in args {
        match num(b) {
            Some(n @ 0..=3) => m |= 1 << n,
            _ => return Err(format!("bank 0-3 expected, found '{b}'")),
        }
    }
    Ok(m)
}

// TRLC-LINKS: REQ-TC-030
fn key_values<'a>(args: &[&'a str]) -> Result<std::collections::HashMap<&'a str, &'a str>, String> {
    let mut kv = std::collections::HashMap::new();
    for a in args {
        let (k, v) = a
            .split_once('=')
            .ok_or_else(|| format!("key=value expected, found '{a}'"))?;
        kv.insert(k, v);
    }
    Ok(kv)
}

// TRLC-LINKS: REQ-TC-030
/// `rdiv clock_mhz= trefi_us= tras= trp= trfc=`: DDR2RRC.
fn rdiv_rrc(args: &[&str]) -> Result<u32, String> {
    let kv = key_values(args)?;
    let f = |k: &str| -> Result<f64, String> {
        kv.get(k)
            .and_then(|v| v.parse().ok())
            .ok_or_else(|| format!("rdiv needs {k}="))
    };
    let r = rdiv(
        (f("clock_mhz")?, f("trefi_us")?),
        (f("tras")? as u32, f("trp")? as u32),
    )
    .ok_or("RDIV out of range 0x001..0x3FFF (HWR 4-83)")?;
    let trfc = match kv.get("trfc") {
        Some(v) => v.parse::<u32>().map_err(|_| "bad trfc".to_string())?,
        None => return Err("rdiv needs trfc= (tRFC in DDR2 clocks, DDR2RRC bits 28-21)".into()),
    };
    if trfc > 0xFF {
        return Err("trfc out of range 0..255".into());
    }
    Ok(trfc << 21 | r)
}

// TRLC-LINKS: REQ-TC-030
/// `ddr2ctlN`: N (0-5).
fn ctl_index(k: &str) -> Result<usize, String> {
    let n: usize = k[7..]
        .parse()
        .map_err(|_| format!("unknown register {k}"))?;
    if n > 5 {
        return Err(format!("unknown register {k}"));
    }
    Ok(n)
}

/// The statements read so far.
struct Statements {
    epctl: Option<u32>,
    banks: Option<u32>,
    rrc: Option<u32>,
    ctl: [Option<u32>; 6],
    wm: Option<u32>,
    wv: Option<u32>,
    delay: u32,
}

type Val<'a> = &'a dyn Fn(usize) -> Result<u32, String>;

impl Statements {
    // TRLC-LINKS: REQ-TC-030
    /// One statement (its words `t`; `val(k)`: word k as a number).
    fn line(&mut self, t: &[&str], val: Val) -> Result<(), String> {
        match t[0] {
            "epctl" => self.epctl = Some(val(1)?),
            "ddr2_banks" => self.banks = Some(bank_mask(&t[1..])?),
            "ddr2rrc" => self.rrc = Some(val(1)?),
            "rdiv" => self.rrc = Some(rdiv_rrc(&t[1..])?),
            k if k.starts_with("ddr2ctl") => {
                let n = ctl_index(k)?;
                self.ctl[n] = Some(val(1)?);
            }
            k => self.other(k, val)?,
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-030
    fn other(&mut self, k: &str, val: Val) -> Result<(), String> {
        match k {
            "wait_mask" => self.wm = Some(val(1)?),
            "wait_value" => self.wv = Some(val(1)?),
            "delay_words" => self.delay = val(1)?,
            k => return Err(format!("unknown statement '{k}'")),
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-030
    /// EPCTL: given, or the reset value with the DDR2 banks.
    fn epctl(&self) -> Result<u32, &'static str> {
        let epctl = match (self.epctl, self.banks) {
            (Some(v), _) => v,
            (None, Some(m)) => (EPCTL_RESET & !0xF) | m,
            (None, None) => return Err("ddr2_banks or epctl is required (EPCTL BnSD, HWR A-21)"),
        };
        if epctl & 0xF == 0 {
            return Err("no bank is selected as DDR2 (EPCTL BnSD)");
        }
        Ok(epctl)
    }

    // TRLC-LINKS: REQ-TC-030, REQ-TC-031
    fn wait(&self) -> Result<Option<(u32, u32)>, &'static str> {
        match (self.wm, self.wv) {
            (None, None) => Ok(None),
            (Some(m), Some(v)) => Ok(Some((m, v))),
            _ => Err("wait_mask and wait_value go together"),
        }
    }

    // TRLC-LINKS: REQ-TC-030
    /// The register writes: DDR2RRC, EPCTL, DDR2CTL1-5, then DDR2CTL0 with power-up start.
    fn writes(&self, (rrc, epctl, c0): (u32, u32, u32)) -> Vec<(u32, u32)> {
        let mut writes = vec![(DDR2RRC, rrc), (EPCTL, epctl)];
        let ctls = self.ctl.iter().enumerate().skip(1);
        writes.extend(ctls.filter_map(|(k, c)| c.map(|v| (DDR2CTL[k], v))));
        writes.push((DDR2CTL[0], c0 | DDR2PSS));
        writes
    }

    // TRLC-LINKS: REQ-TC-030
    fn finish(self) -> Result<ExtInit, &'static str> {
        let c0 = self.ctl[0].ok_or("ddr2ctl0 is required (it starts the power-up)")?;
        let rrc = self
            .rrc
            .ok_or("ddr2rrc or rdiv is required (RDIV != 0, HWR 4-83)")?;
        if rrc & 0x3FFF == 0 {
            return Err("RDIV (DDR2RRC bits 13-0) must not be 0 (HWR 4-83)");
        }
        let epctl = self.epctl()?;
        let writes = self.writes((rrc, epctl, c0));
        let wait = self.wait()?;
        Ok(ExtInit {
            writes,
            wait,
            delay_words: self.delay,
        })
    }
}

impl ExtInit {
    // TRLC-LINKS: REQ-TC-030
    pub fn parse(text: &str) -> Result<ExtInit, ExtError> {
        let mut st = Statements {
            epctl: None,
            banks: None,
            rrc: None,
            ctl: [None; 6],
            wm: None,
            wv: None,
            delay: 128,
        };
        for (ln, raw) in text.lines().enumerate() {
            let l = raw.split('#').next().unwrap_or("").trim();
            if l.is_empty() {
                continue;
            }
            let t: Vec<&str> = l.split_whitespace().collect();
            let val = |k: usize| {
                t.get(k)
                    .and_then(|s| num(s))
                    .ok_or_else(|| format!("number expected in '{l}'"))
            };
            st.line(&t, &val)
                .map_err(|msg| ExtError { line: ln + 1, msg })?;
        }
        st.finish().map_err(|m| ExtError {
            line: 0,
            msg: m.into(),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-030
    #[test]
    fn rdiv_matches_hwr_example() {
        // HWR 4-83: 200 MHz, tREFI 7.8 us, tRAS 9, tRP 3 -> 1548 = 0x60C
        assert_eq!(rdiv((200.0, 7.8), (9, 3)), Some(0x60C));
        assert_eq!(rdiv((1.0, 1.0), (9, 3)), None);
    }

    // TRLC-LINKS: REQ-TC-030
    #[test]
    fn parse_and_order() {
        let x = ExtInit::parse(
            "ddr2_banks 0\nrdiv clock_mhz=200 trefi_us=7.8 tras=9 trp=3 trfc=26\nddr2ctl1 0x94523466\nddr2ctl0 0x00018018\n",
        )
        .unwrap();
        assert_eq!(
            x.writes,
            vec![
                (DDR2RRC, 26 << 21 | 0x60C),
                (EPCTL, 0xF1),
                (0x1813, 0x94523466),
                (0x1812, 0x00018018 | DDR2PSS)
            ]
        );
        assert_eq!(x.wait, None);
    }

    // TRLC-LINKS: REQ-TC-030
    #[test]
    fn required_statements_and_wait() {
        assert!(ExtInit::parse("ddr2_banks 0\nddr2rrc 0x60C\n").is_err());
        assert!(ExtInit::parse("ddr2rrc 0x60C\nddr2ctl0 1\n").is_err());
        assert!(ExtInit::parse("ddr2_banks 7\n").is_err());
        let x = ExtInit::parse(
            "epctl 0xF1\nddr2rrc 0x60C\nddr2ctl0 0x18018\nwait_mask 0x101\nwait_value 0x101\n",
        )
        .unwrap();
        assert_eq!(x.wait, Some((0x101, 0x101)));
    }
}
