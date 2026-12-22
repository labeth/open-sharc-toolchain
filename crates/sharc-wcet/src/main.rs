// ENGMODEL-OWNER-UNIT: FU-TC-WCET
//! `sharc-wcet IMAGE.elf --entry SYM [--annot FILE]...`: proves a bound on the core cycles of
//! one call of SYM. `sharc-wcet IMAGE.elf --graph GRAPH --annot FILE`: checks that a preset's
//! blocks fit one audio block period per DSP (see README.md).

use sharc_wcet::{analyze, annot::Annotations, graph, image::Image, Config};
use std::process::ExitCode;

const USAGE: &str =
    "usage: sharc-wcet IMAGE.elf (--entry SYM)... [--graph FILE] [--annot FILE]... \
[--always-miss] [--no-fetch-conflict] [--ddr2 board|any] [--listing]";

// TRLC-LINKS: REQ-TC-110, REQ-TC-111, REQ-TC-113
fn main() -> ExitCode {
    if sharc_obj::version_asked("sharc-wcet") {
        return ExitCode::SUCCESS;
    }
    match run() {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(2),
        Err(e) => {
            eprintln!("sharc-wcet: {e}");
            ExitCode::FAILURE
        }
    }
}

/// The command line.
#[derive(Default)]
struct Cli {
    image: Option<String>,
    entries: Vec<String>,
    annots: Vec<String>,
    graphf: Option<String>,
    cfg: Config,
    listing: bool,
}

// TRLC-LINKS: REQ-TC-110
/// The value of option `n` (the next argument).
fn val(args: &mut impl Iterator<Item = String>, n: &str) -> Result<String, String> {
    args.next()
        .ok_or_else(|| format!("{n} needs a value\n{USAGE}"))
}

// TRLC-LINKS: REQ-TC-110
fn ddr2_setup(x: &str) -> Result<sharc_wcet::ddr2::Ddr2, String> {
    match x {
        "board" => Ok(sharc_wcet::ddr2::Ddr2::engine_board()),
        "any" => Ok(sharc_wcet::ddr2::Ddr2::any_setup()),
        x => Err(format!("--ddr2 {x}: board or any")),
    }
}

impl Cli {
    // TRLC-LINKS: REQ-TC-110, REQ-TC-113
    /// The options without a value (false: `a` is none of them).
    fn flag(&mut self, a: &str) -> bool {
        match a {
            "--always-miss" => self.cfg.always_miss = true,
            "--listing" => self.listing = true,
            "--no-fetch-conflict" => self.cfg.fetch_block_conflict = false,
            _ => return false,
        }
        true
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-113
    /// One argument (false: `--help`, the usage is printed).
    fn arg(&mut self, a: String, args: &mut impl Iterator<Item = String>) -> Result<bool, String> {
        if self.flag(&a) {
            return Ok(true);
        }
        match a.as_str() {
            "--entry" => self.entries.push(val(args, "--entry")?),
            "--annot" => self.annots.push(val(args, "--annot")?),
            "--graph" => self.graphf = Some(val(args, "--graph")?),
            "--ddr2" => self.cfg.ddr2 = ddr2_setup(&val(args, "--ddr2")?)?,
            "-h" | "--help" => {
                println!("{USAGE}");
                return Ok(false);
            }
            _ => self.positional(a)?,
        }
        Ok(true)
    }

    // TRLC-LINKS: REQ-TC-110
    /// The image (the one argument that is not an option).
    fn positional(&mut self, a: String) -> Result<(), String> {
        if self.image.is_some() || a.starts_with('-') {
            return Err(format!("unexpected argument {a}\n{USAGE}"));
        }
        self.image = Some(a);
        Ok(())
    }
}

// TRLC-LINKS: REQ-TC-112
/// The annotation files, concatenated.
fn annotations(files: &[String]) -> Result<String, String> {
    let mut text = String::new();
    for f in files {
        text.push_str(&std::fs::read_to_string(f).map_err(|e| format!("{f}: {e}"))?);
        text.push('\n');
    }
    Ok(text)
}

// TRLC-LINKS: REQ-TC-110
/// The cycles per instruction of the bound.
fn print_listing(im: &Image, listing: &[(u32, u64)]) {
    for (pc, c) in listing {
        let w = im.word(*pc).unwrap_or(0);
        let d = sharc_isa::decode(w, sharc_isa::Space::Isa)
            .map(|i| i.to_string())
            .unwrap_or_default();
        println!("  {pc:#07x} {c:>4}  {d}");
    }
}

// ENGMODEL-LINKS: IF-TC-WCET-CLI, FLOW-TC-WCET, DO-TC-EXECUTABLE, DO-TC-PRESET-GRAPH, DO-TC-WCET-REPORT, STATE-WCET-FAILED, TR-WCET-FAILED, EVT-SM-WCET-ANALYSIS-ERROR
// TRLC-LINKS: REQ-TC-110, REQ-TC-113
fn run() -> Result<bool, String> {
    let mut args = std::env::args().skip(1);
    let mut cli = Cli::default();
    while let Some(a) = args.next() {
        if !cli.arg(a, &mut args)? {
            return Ok(true);
        }
    }
    let image = cli.image.clone().ok_or(USAGE)?;
    let bytes = std::fs::read(&image).map_err(|e| format!("{image}: {e}"))?;
    let im = Image::from_elf(&bytes)?;
    let ann = Annotations::parse(&annotations(&cli.annots)?, &im)?;
    if let Some(g) = &cli.graphf {
        let gt = std::fs::read_to_string(g).map_err(|e| format!("{g}: {e}"))?;
        let r = graph::check((&im, &ann), &gt, &cli.cfg)?;
        print!("{}", r.text);
        return Ok(r.fits);
    }
    if cli.entries.is_empty() {
        return Err(format!("no --entry\n{USAGE}"));
    }
    bound_entries(&cli, (&im, &ann))
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-111
/// The bound of every entry (true: all are bounded).
fn bound_entries(cli: &Cli, (im, ann): (&Image, &Annotations)) -> Result<bool, String> {
    let mut all = true;
    for e in &cli.entries {
        let r = analyze((im, ann), e, &cli.cfg)?;
        print!("{}", r.text(im));
        if cli.listing {
            print_listing(im, &r.listing);
        }
        all &= r.wcet.is_some();
    }
    Ok(all)
}
