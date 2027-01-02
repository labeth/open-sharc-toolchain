// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! `sharc-cc`: the SHARC compiler backend and driver.
//!
//! Pipeline: `sir` module -> [`legalize`] (helper calls for operations without a short
//! SHARC sequence) -> [`isel`] (machine IR over virtual registers) -> [`regalloc`] ->
//! [`frame`] (prologue, epilogue, call and return sequences, docs/abi.md) -> [`peep`]
//! (local clean-ups) -> assembly text for `sharc-as`.

pub mod addrspan;
mod anchor;
pub mod blockdeps;
pub mod branch;
pub mod bundle;
pub mod carried;
pub mod circ;
pub mod clockgain;
pub mod clockk;
mod clockk_call;
mod clockk_diag;
mod clockk_shim;
mod clockk_spec;
pub mod clockprof;
mod costdump;
mod costsim;
pub mod cpool;
pub mod cstream;
pub mod dagdist;
pub mod dagsplit;
pub mod dp;
pub mod driver;
mod emit;
pub mod endcheck;
pub mod extmem;
pub mod frame;
pub mod fstream;
pub mod hooks;
mod init_table;
pub mod ipra;
pub mod isel;
mod kept;
pub mod legalize;
pub mod listsched;
pub mod loopcheck;
pub mod mfpair;
pub mod mir;
pub mod mirsim;
pub mod modefill;
mod orders;
mod outer;
pub mod pairspill;
mod par;
pub mod peep;
pub mod peep_proven;
pub mod postsched;
pub mod profile;
pub mod ptr_roots;
pub mod pxfwd;
pub mod racheck;
pub mod recolor;
pub mod regalloc;
pub mod regs;
pub mod rndmode;
pub mod sched;
pub mod seed;
pub mod silicon;
pub mod simd;
pub mod sirin;
pub mod slotfill;
pub mod slp;
pub mod slp_tv;
pub mod slpblock;
mod slptrial;
pub mod spillhome;
pub mod spillidx;
pub mod splitstore;
pub mod sstream;
pub mod target;
pub mod volorder;
pub mod wcet;
pub mod window;
pub mod wp;

#[cfg(kani)]
mod kani_proofs;

pub use emit::{emit, emit_with};
use legalize::Unsupported;
use mir::MFunc;
use sir::{InitWord, Module, Space};

/// Compiles every function of a module to machine IR with physical registers (with the
/// hooks the environment enables, e.g. `SHARC_CC_PROVEN_PEEP=1`; none by default;
/// `SHARC_CC_IPA_RA=1`: per-callee clobber sets, [`ipra`]).
// TRLC-LINKS: REQ-TC-052
pub fn compile_mir(m: &Module) -> Result<(Module, Vec<MFunc>), Unsupported> {
    let ipa_ra = std::env::var_os("SHARC_CC_IPA_RA").is_some_and(|v| v != "0");
    compile_mir_env(m, ipa_ra)
}

// TRLC-LINKS: REQ-TC-052
/// [`compile_mir`] with per-callee clobber sets on or off (`-fipa-ra`, [`ipra`]).
pub fn compile_mir_env(m: &Module, ipa_ra: bool) -> Result<(Module, Vec<MFunc>), Unsupported> {
    peep::with_ret_fill(peep::ret_fill_from_env(), || {
        seed::with(seed::from_env(), || {
            dagsplit::with_same_loads(dagsplit::same_loads_from_env(), || {
                compile_mir_ipra(
                    m,
                    &hooks::Active::for_opts(&driver::Opts::default()),
                    ipa_ra,
                )
            })
        })
    })
}

// TRLC-LINKS: REQ-TC-052
/// [`compile_mir`] with the active hooks: machine-IR passes at [`hooks::Point::AfterPeep`]
/// and observers of every stage.
pub fn compile_mir_with(
    m: &Module,
    hk: &hooks::Active,
) -> Result<(Module, Vec<MFunc>), Unsupported> {
    compile_mir_ipra(m, hk, false)
}

// TRLC-LINKS: REQ-TC-052
/// [`compile_mir_with`]; `ipa_ra` (`-fipa-ra`): the functions of the module are compiled
/// callees first, and each caller knows what its callees in the module write
/// ([`ipra`]). The functions come back in module order either way.
pub fn compile_mir_ipra(
    m: &Module,
    hk: &hooks::Active,
    ipa_ra: bool,
) -> Result<(Module, Vec<MFunc>), Unsupported> {
    let mut m = legalize_module(m, hk)?;
    let mut fc = FnCompiler::new(&m, hk);
    let out = if ipa_ra {
        let mut res = ipra::compile_program(&[&m], &mut |_, f, cl| fc.compile(f, cl))?;
        res.pop().unwrap_or_default()
    } else if hk.mir_passive() && par::jobs() > 1 {
        compile_apart(&m, &mut fc.pools)?
    } else {
        let none = ipra::Clobbers::new();
        m.funcs
            .iter()
            .map(|f| fc.compile(f, &none))
            .collect::<Result<_, _>>()?
    };
    let pools = fc.pools;
    add_pools(&mut m, &out, pools);
    Ok((m, out))
}

// TRLC-LINKS: REQ-TC-1390
/// The functions of the legalized module `m` compiled as [`FnCompiler::compile`] compiles
/// them one after another, each on its own (crate::par: on several threads, the largest
/// first), with no hooks (the caller's have no machine-IR pass and no observer); their
/// constant pools into `pools`. The first failing function's error, in module order.
fn compile_apart(m: &Module, pools: &mut Pools) -> Result<Vec<MFunc>, Unsupported> {
    let none = ipra::Clobbers::new();
    let quiet = hooks::Active::default();
    let done = par::map(&m.funcs, sir_insts, |f| {
        let mut fc = FnCompiler::new(m, &quiet);
        fc.compile(f, &none).map(|mf| (mf, fc.pools))
    });
    let mut out = Vec::with_capacity(done.len());
    for d in done {
        let (mf, p) = d?;
        pools.extend(p);
        out.push(mf);
    }
    Ok(out)
}

/// Constant pools and stream tables of compiled functions (crate::cpool, crate::cstream), by
/// function name.
pub type Pools = std::collections::BTreeMap<String, Vec<sir::Global>>;

// TRLC-LINKS: REQ-TC-053
/// Adds the constant pools of `funcs` to `m`, in the order of `funcs` (module order).
pub fn add_pools(m: &mut Module, funcs: &[MFunc], mut pools: Pools) {
    m.globals.extend(
        funcs
            .iter()
            .flat_map(|f| pools.remove(&f.name).unwrap_or_default()),
    );
}

// TRLC-LINKS: REQ-TC-217
/// The module after [`legalize`] (observed), verified.
pub fn legalize_module(m: &Module, hk: &hooks::Active) -> Result<Module, Unsupported> {
    let mut m = m.clone();
    if hk.observing() {
        let before = m.clone();
        legalize::legalize(&mut m)?;
        hk.notify(&hooks::Event::SirModule {
            pass: "legalize",
            before: &before,
            after: &m,
        })
        .map_err(Unsupported)?;
    } else {
        legalize::legalize(&mut m)?;
    }
    init_table::compact(&mut m);
    sir::verify_module(&m)
        .map_err(|e| Unsupported(format!("legalized IR does not verify: {}", e)))?;
    Ok(m)
}

/// A finished function and its constant pool and stream tables.
type Finished = (MFunc, Vec<sir::Global>);

/// Compiles the functions of one legalized module to finished machine IR
/// ([`FnCompiler::compile`]) and collects their constant pools ([`add_pools`]).
pub struct FnCompiler<'a> {
    m: &'a Module,
    hk: &'a hooks::Active,
    /// The constant pools of the functions compiled so far.
    pub pools: Pools,
}

impl std::fmt::Debug for FnCompiler<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("FnCompiler")
            .field("pools", &self.pools)
            .finish_non_exhaustive()
    }
}

/// A selected function and its allocation: the base, the allocated function and the
/// registers it uses.
struct Allocated {
    base: MFunc,
    mf: MFunc,
    used: std::collections::BTreeSet<mir::Reg>,
    /// Allocated with pointers steered (regalloc::with_steering).
    steered: bool,
    /// Allocated with modify registers rotated, and the rotation window
    /// (regalloc::with_m_rotation).
    rotated: Option<usize>,
}

/// An allocation: the code and the registers it uses.
type Alloc = (MFunc, std::collections::BTreeSet<mir::Reg>);

// TRLC-LINKS: REQ-TC-220, REQ-TC-1332
/// `cands` without those whose code an earlier one has ([`Allocated::same_code`]).
fn distinct(cands: Vec<Allocated>) -> Vec<Allocated> {
    let mut out: Vec<Allocated> = Vec::new();
    for a in cands {
        if !out.iter().any(|o| o.same_code(&a)) {
            out.push(a);
        }
    }
    out
}

impl Allocated {
    // TRLC-LINKS: REQ-TC-096, REQ-TC-1332
    /// The allocation `(mf, used)` of this one's selection with modify registers rotated
    /// within `window`.
    fn rotated_to(&self, window: usize, (mf, used): Alloc) -> Allocated {
        Allocated {
            base: self.base.clone(),
            mf,
            used,
            rotated: Some(window),
            steered: self.steered,
        }
    }

    // TRLC-LINKS: REQ-TC-220, REQ-TC-1332
    /// Whether `other` has the same code to finish: its selection, its allocation and the
    /// registers it uses, every field of them ([`FnCompiler::finish_allocated`] reads no
    /// other; steering and rotation are only how the allocation came about).
    fn same_code(&self, other: &Allocated) -> bool {
        self.used == other.used
            && self.mf.insts == other.mf.insts
            && format!("{:?}", (&self.mf, &self.base)) == format!("{:?}", (&other.mf, &other.base))
    }

    // TRLC-LINKS: REQ-TC-096, REQ-TC-175
    /// The allocator settings of the variant, for a choice's place ([`replay_ctx`]).
    fn variant_bits(&self) -> u64 {
        let rot = self.rotated.map_or(0, |w| (w as u64) << 1 | 1);
        rot << 1 | u64::from(self.steered)
    }
}

impl<'a> FnCompiler<'a> {
    // TRLC-LINKS: REQ-TC-232
    /// A compiler for the functions of the legalized module `m`, observed by `hk`.
    pub fn new(m: &'a Module, hk: &'a hooks::Active) -> Self {
        FnCompiler {
            m,
            hk,
            pools: Pools::new(),
        }
    }

    // TRLC-LINKS: REQ-TC-232
    // ENGMODEL-LINKS: SM-TC-CC-FUNCTION, STATE-CCF-DONE
    /// Compiles one function of the module to finished machine IR. `clobbers`: what known
    /// callees write, by symbol as `f` names them ([`ipra`]; empty: the ABI set for every
    /// call). The function's constant pool, if any, goes into [`FnCompiler::pools`].
    pub fn compile(
        &mut self,
        f: &sir::Function,
        clobbers: &ipra::Clobbers,
    ) -> Result<MFunc, Unsupported> {
        STREAM_HINT.with(|h| h.set(None));
        slptrial::clear_decided();
        let (done, globals) = slptrial::keeping_results(|| self.compile_press_choice(f, clobbers))?;
        if std::env::var_os("SHARC_CC_VARIANT_TRACE").is_some() {
            eprintln!("final {}: {:?}", done.name, cost_parts(&done));
        }
        if !globals.is_empty() {
            self.pools.insert(done.name.clone(), globals);
        }
        Ok(done)
    }

    // TRLC-LINKS: REQ-TC-175, REQ-TC-341, REQ-TC-053
    /// `f` finished ([`FnCompiler::compile_in_order`]) with its SIMD regions in the
    /// register-pressure-aware order (slpblock::press), or, when that order changed some
    /// region, also with every region in the interleaved order (slpblock::without_press) and
    /// the region constants in slots (regalloc::without_region_remat), as before both, and
    /// the pressure-aware code kept only when it is clearly cheaper ([`press_clearly_cheaper`]).
    /// A function without loops is compiled in the interleaved order only: its code runs once,
    /// and a smaller size only moves the code after it (trk 2156x: `instanceConstants` 76
    /// words shorter put `compute` where its PM accesses stall 7 cycles more per block). Which order is faster
    /// depends on the whole function's allocation, not on the region alone (trk: pressure
    /// order 10 c/s faster at a peak of 9 live values; rotary: 3-5 c/s slower). A failing
    /// second compilation is left out, unless the failure is an observer's finding.
    /// `SHARC_CC_SLP_PRESS` set compiles only the way it says.
    fn compile_press_choice(
        &self,
        f: &sir::Function,
        clobbers: &ipra::Clobbers,
    ) -> Result<Finished, Unsupported> {
        if std::env::var_os("SHARC_CC_SLP_PRESS").is_some() {
            return self.compile_in_order(f, clobbers);
        }
        let large = replays(f);
        let (pressed, used) = with_replay(large.then_some(Replay::Record), || {
            slpblock::recording_press(|| self.compile_in_order(f, clobbers))
        });
        let pressed = pressed?;
        if !used {
            return Ok(pressed);
        }
        if regalloc::natural_loops(&regalloc::cfg(&pressed.0)).is_empty() {
            return slpblock::without_press(|| {
                regalloc::without_region_remat(|| self.compile_in_order(f, clobbers))
            });
        }
        let plain = || regalloc::without_region_remat(|| self.compile_in_order(f, clobbers));
        let alt = with_replay(large.then_some(Replay::Replay), || {
            slpblock::without_press(plain)
        });
        let alt = match alt {
            Ok(v) => v,
            Err(e) if hooks::is_finding(&e.0) => return Err(e),
            Err(_) => return Ok(pressed),
        };
        let c = (ordered_cost(&alt.0), ordered_cost(&pressed.0));
        let choice = Choice {
            kind: "interleave",
            name: &f.name,
            cost: c,
            est: !press_clearly_cheaper(c.1, c.0),
            ctx: None,
        };
        Ok(if choice.taken() { alt } else { pressed })
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-220
    /// `f` finished ([`FnCompiler::compile_finished`]) with free data registers taken in
    /// allocation order, or in least-recently-freed order (regalloc::with_lru_data) as a
    /// first allocation in that order ([`FnCompiler::probe_lru`], [`lru_verdict`]) decides:
    /// clearly cheaper, the compilation in allocation order stops there and `f` is compiled
    /// in that order only; close, `f` is compiled both ways and the finished code that is
    /// cheaper ([`ordered_cost`]) kept. Only the finished code shows a close call: the
    /// allocation it changes is followed by other variants and stream variants, and the
    /// estimate of the first allocation alone picked the slower order in 2 of 10 Faust
    /// bench/CPU pairs (rotary 2146x 10 c/s). `SHARC_CC_LRU_DATA=0` / `=1` compiles only
    /// without / with it. A failing second compilation is left out, unless the failure is
    /// an observer's finding.
    fn compile_in_order(
        &self,
        f: &sir::Function,
        clobbers: &ipra::Clobbers,
    ) -> Result<Finished, Unsupported> {
        if f.attrs.no_opt {
            return circ::with_rings(false, || self.compile_plain(f, clobbers));
        }
        // Both orders, the rings' and the reserved register's allocations share the SIMD
        // forms their trials build (crate::slptrial).
        slptrial::scope(|| self.compile_both_orders(f, clobbers))
    }

    // TRLC-LINKS: REQ-TC-1620
    /// `f` compiled for `-O0`: one allocation, and after it only the passes that the machine
    /// needs. Nothing is moved, paired or left out.
    fn compile_plain(
        &self,
        f: &sir::Function,
        clobbers: &ipra::Clobbers,
    ) -> Result<Finished, Unsupported> {
        let (mut mf, mut used, ..) = alloc_piped(self.select(f, clobbers)?)?;
        let pool = constant_pool(&mut mf, &mut used).into_iter().collect();
        let hk = self.hk;
        hk.mir_stage("frame", &mut mf, |mf| frame::finish(mf, &used))
            .map_err(Unsupported)?;
        modify_stage(hk, &mut mf)?;
        hk.mir_stage("bundle_finalize", &mut mf, bundle::finalize)
            .map_err(Unsupported)?;
        hk.mir_stage("finish_loops", &mut mf, peep::finish_loops)
            .map_err(Unsupported)?;
        finish_checks(&mut mf)?;
        Ok((mf, pool))
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-220, REQ-TC-470
    /// [`FnCompiler::compile_in_order`] inside the SIMD trials' scope.
    fn compile_both_orders(
        &self,
        f: &sir::Function,
        clobbers: &ipra::Clobbers,
    ) -> Result<Finished, Unsupported> {
        let knob = std::env::var("SHARC_CC_LRU_DATA").ok();
        if let Some(lru) = lru_forced(knob.as_deref()) {
            return self.in_order(f, clobbers, lru);
        }
        let outer = LRU_PROBE.with(|c| c.replace(Some(LruVerdict::Pending)));
        // The second order on a thread of its own when it may (crate::orders): the same.
        if let Some(done) = self.orders_apart(f, clobbers, outer) {
            return done;
        }
        let plain = self.in_order(f, clobbers, false);
        let verdict = LRU_PROBE.with(|c| c.replace(outer));
        record_lru(verdict);
        if verdict == Some(LruVerdict::Clear) {
            return self.in_order(f, clobbers, true);
        }
        let plain = plain?;
        if verdict != Some(LruVerdict::Close) {
            return Ok(plain);
        }
        let alt = self.in_order(f, clobbers, true);
        self.closer(f, plain, alt)
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-220
    /// `f` finished ([`FnCompiler::compile_finished`]) in one register order: least recently
    /// freed first (`lru`) or allocation order.
    fn in_order(
        &self,
        f: &sir::Function,
        clobbers: &ipra::Clobbers,
        lru: bool,
    ) -> Result<Finished, Unsupported> {
        seed::begin_function(&f.name);
        let finished = || regalloc::with_lru_data(lru, || self.compile_finished(f, clobbers));
        match finished() {
            // 40-bit spill code that would take PX from a value on its way: the moves of
            // PX stay whole and in order (crate::regalloc::pxsafe).
            Err(e) if regalloc::px_spilled(&e) => {
                seed::begin_function(&f.name);
                sched::with_px_in_order(true, finished)
            }
            r => r,
        }
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-220
    /// Of `f` compiled in allocation order (`plain`) and in least-recently-freed order
    /// (`alt`), the cheaper ([`ordered_cost`]); `plain` when `alt` failed, unless the failure
    /// is an observer's finding.
    fn closer(
        &self,
        f: &sir::Function,
        plain: Finished,
        alt: Result<Finished, Unsupported>,
    ) -> Result<Finished, Unsupported> {
        let alt = match alt {
            Ok(v) => v,
            Err(e) if hooks::is_finding(&e.0) => return Err(e),
            Err(_) => return Ok(plain),
        };
        let c = (ordered_cost(&alt.0), ordered_cost(&plain.0));
        let choice = Choice {
            kind: "lru",
            name: &f.name,
            cost: c,
            est: c.0 < c.1,
            ctx: None,
        };
        Ok(if choice.taken() { alt } else { plain })
    }

    // TRLC-LINKS: REQ-TC-232
    /// `f` allocated ([`FnCompiler::with_or_without_rings`]) and finished with its stream
    /// variants ([`FnCompiler::finish_cheapest`]), and its constant pool and stream tables.
    fn compile_finished(
        &self,
        f: &sir::Function,
        clobbers: &ipra::Clobbers,
    ) -> Result<Finished, Unsupported> {
        let cands = self.with_or_without_rings(f, clobbers)?;
        let (best, short) = self.finish_cheapest(cands)?;
        match short {
            Some(r) => self.with_reserved_stream((f, clobbers), r, best),
            None => Ok(best),
        }
    }

    // TRLC-LINKS: REQ-TC-220, REQ-TC-468
    /// Each allocation of `cands` (a choice first, then the runners-up its estimate found
    /// close) finished with its stream variants ([`FnCompiler::finish_allocated`]): the
    /// cheapest ([`ordered_cost`]; the first on a tie) and the index register its struct
    /// stream lacks, if any (`stream_register_short`). A failing runner-up is left out,
    /// unless the failure is an observer's finding; so is one whose allocation an earlier
    /// candidate already has ([`Allocated::same_code`]: finishing it again gives the same
    /// code, and in clocked code a function is finished many times).
    fn finish_cheapest(
        &self,
        cands: Vec<Allocated>,
    ) -> Result<(Finished, Option<mir::Reg>), Unsupported> {
        let mut it = cands.into_iter();
        let first = it
            .next()
            .ok_or_else(|| Unsupported("no allocation".into()))?;
        let mut best = self.finish_allocated(&first)?;
        let mut seen = vec![first];
        for a in it {
            if seen.iter().any(|s| s.same_code(&a)) {
                continue;
            }
            let alt = self.finish_allocated(&a);
            seen.push(a);
            let a = seen.last().expect("just pushed");
            let alt = match alt {
                Ok(v) => v,
                Err(e) if hooks::is_finding(&e.0) => return Err(e),
                Err(_) => continue,
            };
            if std::env::var_os("SHARC_CC_VARIANT_TRACE").is_some() {
                eprintln!(
                    "runner-up {}: {} vs {}",
                    a.base.name,
                    ordered_cost(&alt.0 .0),
                    ordered_cost(&best.0 .0)
                );
            }
            if ordered_cost(&alt.0 .0) < ordered_cost(&best.0 .0) {
                best = alt;
            }
        }
        Ok(best)
    }

    // TRLC-LINKS: REQ-TC-232, REQ-TC-468
    /// The allocation `a` finished with its stream variants ([`FnCompiler::with_streams`]),
    /// and the index register its struct stream lacks, if any (`stream_register_short`).
    fn finish_allocated(&self, a: &Allocated) -> Result<(Finished, Option<mir::Reg>), Unsupported> {
        let (mut mf, mut used) = (a.mf.clone(), a.used.clone());
        let pool: Vec<sir::Global> = constant_pool(&mut mf, &mut used).into_iter().collect();
        self.observe("simd_pipeline_regalloc", Some(&a.base), &mf)?;
        if std::env::var_os("SHARC_CC_DUMP").is_some() {
            eprintln!("== {} after isel\n{}", a.base.name, a.base.listing());
            eprintln!("== {} after regalloc\n{}", mf.name, mf.listing());
        }
        let short = stream_register_short(&mf, &used);
        if std::env::var_os("SHARC_CC_NOSIMD").is_none()
            && std::env::var_os("SHARC_CC_NOPIPE").is_none()
            && outer::version(self.m, &a.base, &mut mf)
        {
            used.extend(mf.insts.iter().flat_map(|m| m.defs_uses().0));
        }
        let done = finish_function(self.hk, mf, &used)?;
        Ok((self.with_streams(a, (done, pool))?, short))
    }

    // TRLC-LINKS: REQ-TC-546, REQ-TC-468
    /// `best` or, when estimated cheaper on the finished code ([`ordered_cost`]), `f` allocated
    /// with the index register `r` kept free (regalloc::with_reserved; the whole variant search
    /// of [`FnCompiler::with_or_without_rings`]: one allocation with the first choice's settings
    /// measured far slower) and finished with its stream variants ([`FnCompiler::with_streams`]),
    /// so a struct stream (crate::sstream) gets a register. A failing variant is left out,
    /// unless the failure is an observer's finding.
    fn with_reserved_stream(
        &self,
        (f, clobbers): (&sir::Function, &ipra::Clobbers),
        r: mir::Reg,
        best: Finished,
    ) -> Result<Finished, Unsupported> {
        let alt = regalloc::with_reserved(Some(r), || -> Result<Finished, Unsupported> {
            let cands = self.with_or_without_rings(f, clobbers)?;
            Ok(self.finish_cheapest(cands)?.0)
        });
        let alt = match alt {
            Ok(v) => v,
            Err(e) if hooks::is_finding(&e.0) => return Err(e),
            Err(_) => return Ok(best),
        };
        let (new, old) = (ordered_cost(&alt.0), ordered_cost(&best.0));
        if std::env::var_os("SHARC_CC_CSTREAM_TRACE").is_some() {
            eprintln!("reserved {r:?} for {}: {new} vs {old}", f.name);
        }
        Ok(if new < old { alt } else { best })
    }

    // TRLC-LINKS: REQ-TC-462, REQ-TC-463, REQ-TC-335, REQ-TC-468
    /// The finished function `best` (with its constant pool) or, when estimated cheaper on
    /// the finished code ([`ordered_cost`]), the allocation `a` finished with constant streams
    /// (crate::cstream) in one of their modes and/or frame streams (crate::fstream), with its
    /// tables and pool. A variant whose finishing fails is left out, unless the failure is an
    /// observer's finding ([`hooks::is_finding`]): that fails the compilation.
    fn with_streams(
        &self,
        a: &Allocated,
        best: (MFunc, Vec<sir::Global>),
    ) -> Result<(MFunc, Vec<sir::Global>), Unsupported> {
        let mut best = (ordered_cost(&best.0), best);
        let kinds = stream_kinds(&a.mf);
        if !kinds.is_empty() && std::env::var_os("SHARC_CC_CSTREAM_TRACE").is_some() {
            eprintln!("cstream {} base: {}", a.mf.name, best.0);
        }
        let hint = stream_hint(&a.base);
        let searched = hint.is_none() && !kinds.is_empty();
        let tried = kinds
            .into_iter()
            .enumerate()
            .filter(|(_, v)| hint.is_none_or(|h| h == Some(*v)));
        let mut won = None;
        for (i, v) in tried {
            if let Some(c) = self.stream_variant(a, v, i)?.filter(|c| c.0 < best.0) {
                best = c;
                won = Some(v);
            }
        }
        set_stream_hint(&a.base, won, searched);
        Ok(best.1)
    }

    // TRLC-LINKS: REQ-TC-462, REQ-TC-463, REQ-TC-335, REQ-TC-468, REQ-TC-535
    /// The allocation `a` finished with constant streams in mode `kind.mode` (crate::cstream),
    /// frame streams if `kind.frame` (crate::fstream) and struct streams if `kind.strukt`
    /// (crate::sstream), its tables and constant pool, and its
    /// cost ([`ordered_cost`]); None when no loop gets a stream or finishing fails, an error
    /// when the failure is an observer's finding ([`hooks::is_finding`]).
    /// `SHARC_CC_CSTREAM_TRACE` prints the costs (`=force`: and reports this variant as free,
    /// so it is kept; `=force<i>`: only variant `i` of [`stream_kinds`]; measurements).
    fn stream_variant(
        &self,
        a: &Allocated,
        kind: StreamKind,
        i: usize,
    ) -> Result<Option<(u64, Finished)>, Unsupported> {
        let (mut mf, mut used) = (a.mf.clone(), a.used.clone());
        let tables = kind
            .mode
            .map_or_else(Vec::new, |m| cstream::apply(&mut mf, m, &mut used));
        let planned = kind.frame && fstream::plan(&mut mf, &mut used);
        if tables.is_empty() && !planned && !kind.strukt {
            return Ok(None);
        }
        let mut globals: Vec<sir::Global> = tables.into_iter().map(stream_table).collect();
        globals.extend(constant_pool(&mut mf, &mut used));
        let what = format!(
            "cstream {} {i} {:?} frame {} struct {}",
            a.mf.name, kind.mode, planned, kind.strukt
        );
        let finished = sstream::with_struct_streams(kind.strukt, || {
            finished_variant(self.hk, (mf, &used), &what)
        });
        let Some(done) = finished? else {
            return Ok(None);
        };
        let cost = variant_cost(&done, &what, i);
        Ok(Some((cost, (done, globals))))
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-220
    /// The allocations of `f` ([`FnCompiler::allocate`]) with its rings in DAG registers
    /// (crate::circ), or without them when that would spill an index register or the first
    /// is estimated no faster ([`weighted_size`]): rings take index registers that other
    /// pointers may then lack.
    fn with_or_without_rings(
        &self,
        f: &sir::Function,
        clobbers: &ipra::Clobbers,
    ) -> Result<Vec<Allocated>, Unsupported> {
        let without = || circ::with_rings(false, || self.allocate(f, self.select(f, clobbers)?));
        let sel = self.select(f, clobbers);
        let ctx = sel.as_ref().ok().map(replay_ctx);
        if ctx.is_some_and(|c| replayed("rings", c) == Some(false)) {
            return without();
        }
        let a = match sel.and_then(|b| self.allocate(f, b)) {
            Err(e) if regalloc::circ_spilled(&e) => return without(),
            r => r?,
        };
        if a[0].base.circ.is_empty() {
            return Ok(a);
        }
        let b = without()?;
        let (new, old) = (weighted_size(&a[0].mf), weighted_size(&b[0].mf));
        let choice = Choice {
            kind: "rings",
            name: &f.name,
            cost: (new, old),
            est: new < old,
            ctx,
        };
        Ok(if choice.taken() { a } else { b })
    }

    // TRLC-LINKS: REQ-TC-203
    /// Observers see `after` (and `before`) at `stage`.
    fn observe(
        &self,
        stage: &'static str,
        before: Option<&MFunc>,
        after: &MFunc,
    ) -> Result<(), Unsupported> {
        if !self.hk.observing() {
            return Ok(());
        }
        self.hk
            .notify(&hooks::Event::Mir {
                stage,
                before,
                after,
            })
            .map_err(Unsupported)
    }

    // TRLC-LINKS: REQ-TC-232
    // ENGMODEL-LINKS: STATE-CCF-SELECTING, TR-CCF-SELECTED, TR-CCF-SELECT-FAILED, EVT-SM-CCF-SELECTED, EVT-SM-CCF-UNSUPPORTED
    /// Instruction selection of `f` with the callees' clobber sets, checked and cleaned up
    /// for allocation.
    fn select(&self, f: &sir::Function, clobbers: &ipra::Clobbers) -> Result<MFunc, Unsupported> {
        let mut base = isel::select(self.m, f)?;
        base.call_clobbers = clobbers.clone();
        base.data_syms = default_section_objects(self.m);
        self.observe("isel", None, &base)?;
        check_interrupt_calls(&base)?;
        prepare_allocation(&mut base, f.values.contains(&sir::Type::F40));
        Ok(base)
    }

    // TRLC-LINKS: REQ-TC-220, REQ-TC-232
    // ENGMODEL-LINKS: STATE-CCF-ALLOCATING, TR-CCF-TRIAL, TR-CCF-CHOSEN, TR-CCF-ALLOC-FAILED, EVT-SM-CCF-TRIAL, EVT-SM-CCF-CHOSEN
    /// The allocation of `base`, or of its variants with steered pointers, rotated M
    /// registers, hard-wired M registers or multiplier/ALU group preferences when those are
    /// estimated no slower ([`FnCompiler::steered_variant`], [`FnCompiler::rotated_variant`],
    /// [`FnCompiler::fixed_m_variant`], [`FnCompiler::paired_variant`]).
    // TRLC-LINKS: REQ-TC-053, REQ-TC-470
    fn allocate(&self, f: &sir::Function, base: MFunc) -> Result<Vec<Allocated>, Unsupported> {
        // The variants share the SIMD forms their trials build (crate::slptrial).
        slptrial::scope(|| self.allocate_variants(f, base))
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-470
    /// [`FnCompiler::allocate`] inside the SIMD trials' scope.
    fn allocate_variants(
        &self,
        f: &sir::Function,
        base: MFunc,
    ) -> Result<Vec<Allocated>, Unsupported> {
        let knob = std::env::var("SHARC_CC_SHOME").ok();
        let force = knob.as_deref() == Some("2");
        let ctx = replay_ctx(&base);
        if let Some(homed) = self.replayed_homes(f, &base, (knob.is_none(), ctx)) {
            return homed;
        }
        let first = regalloc::with_shome(force, || self.variant_chain(f, base.clone()))?;
        if force || knob.as_deref() == Some("0") || !regalloc::may_home(&first[0].mf) {
            return Ok(first);
        }
        self.shome_variant(f, (base, first), ctx)
    }

    // TRLC-LINKS: REQ-TC-697, REQ-TC-175
    /// While replaying a choice for S-register homes at `ctx` ([`replayed`]; `free`: no
    /// `SHARC_CC_SHOME`): the variant chain of `base` with homes, unless it fails (then the
    /// choice is made again).
    fn replayed_homes(
        &self,
        f: &sir::Function,
        base: &MFunc,
        (free, ctx): (bool, u64),
    ) -> Option<Result<Vec<Allocated>, Unsupported>> {
        if !free || replayed("shome", ctx) != Some(true) {
            return None;
        }
        match regalloc::with_shome(true, || self.variant_chain(f, base.clone())) {
            Err(e) if hooks::is_finding(&e.0) => Some(Err(e)),
            Err(_) => None,
            ok => Some(ok),
        }
    }

    // TRLC-LINKS: REQ-TC-697, REQ-TC-175
    /// Whether [`FnCompiler::shome_variant`] keeps `base`'s allocation without homes unrun:
    /// a replayed choice against them ([`replayed`]) or homes that change nothing in a large
    /// function's first allocation ([`FnCompiler::homes_change_nothing`], noted as not taken).
    fn skip_homes(&self, f: &sir::Function, base: &MFunc, ctx: u64) -> Result<bool, Unsupported> {
        if replayed("shome", ctx) == Some(false) {
            return Ok(true);
        }
        if base.insts.len() < SHOME_FIRST_INSTS || !self.homes_change_nothing(f, base)? {
            return Ok(false);
        }
        if std::env::var_os("SHARC_CC_SHOME_TRACE").is_some() {
            eprintln!("{}: S-register homes change no first allocation", f.name);
        }
        record("shome", ctx, (false, false));
        Ok(true)
    }

    // TRLC-LINKS: REQ-TC-697, REQ-TC-175, REQ-TC-052
    /// `cur`, or the allocations of `base` with S-register homes (regalloc::with_shome) when
    /// the first one's finished code is estimated faster ([`finished_size`]) than `cur`'s
    /// first: a home holds a lane 1 value in its partner's PEy half up to its first use,
    /// which frees a register but keeps the partner from spilling. `SHARC_CC_SHOME=0` never
    /// tries it, `=2` always takes it.
    fn shome_variant(
        &self,
        f: &sir::Function,
        (base, cur): (MFunc, Vec<Allocated>),
        ctx: u64,
    ) -> Result<Vec<Allocated>, Unsupported> {
        if self.skip_homes(f, &base, ctx)? {
            return Ok(cur);
        }
        let alt = match regalloc::with_shome(true, || self.variant_chain(f, base)) {
            Ok(a) => a,
            Err(e) if hooks::is_finding(&e.0) => return Err(e),
            Err(_) => return Ok(cur),
        };
        let (new, old) = (
            finished_size(&alt[0].mf, &alt[0].used),
            finished_size(&cur[0].mf, &cur[0].used),
        );
        if std::env::var_os("SHARC_CC_SHOME_TRACE").is_some() {
            eprintln!("{}: S-register homes {new} against {old}", f.name);
        }
        // A close call is made again when replayed: the region order can turn it (trk 2156x:
        // homes 2905 against 2927 pressed, 2938 against 2917 interleaved).
        record("shome", ctx, (new < old, estimates_close(new, old)));
        Ok(if new < old { alt } else { cur })
    }

    // TRLC-LINKS: REQ-TC-697, REQ-TC-470
    /// Whether `base`'s first allocation ([`pipeline_and_allocate`]) with S-register homes on
    /// is the one without them (the same code and registers): then the variants after it are
    /// taken as the same too, and the chain with homes is not run (tape_echo: every comparison
    /// of the two chains was equal). `SHARC_CC_SHOME_FIRST=0` runs it anyway.
    fn homes_change_nothing(&self, f: &sir::Function, base: &MFunc) -> Result<bool, Unsupported> {
        if std::env::var_os("SHARC_CC_SHOME_FIRST").is_some_and(|v| v == "0") {
            return Ok(false);
        }
        let homed = regalloc::with_shome(true, || trial_ok(pipeline_and_allocate(base, &f.attrs)))?;
        let plain = trial_ok(pipeline_and_allocate(base, &f.attrs))?;
        Ok(match (homed, plain) {
            (Some(h), Some(p)) => h.0.insts == p.0.insts && h.1 == p.1,
            _ => false,
        })
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-470
    /// The allocation of `base` and its steered, rotated, hard-wired-M and paired variants
    /// (the choice first, then close runners-up: [`FnCompiler::later_variants`]).
    fn variant_chain(&self, f: &sir::Function, base: MFunc) -> Result<Vec<Allocated>, Unsupported> {
        if let Some(fixed) = self.replayed_fixed_m(f, &base)? {
            return Ok(fixed);
        }
        let (mf, used) = pipeline_and_allocate(&base, &f.attrs)?;
        let first = Allocated {
            base,
            mf,
            used,
            steered: false,
            rotated: None,
        };
        self.probe_lru(f, &first)?;
        self.later_variants(f, first)
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-220
    /// At the first allocation of [`FnCompiler::compile_in_order`]'s first compilation:
    /// notes (`LRU_PROBE`) the [`lru_verdict`] on `cur`'s code allocated with free data
    /// registers taken least recently freed first (regalloc::with_lru_data) against `cur`
    /// ([`best_size`], plus a save and a restore per callee-saved register it adds; no
    /// verdict when the code is the same; [`lru_confirmed`]: a small function's clear verdict
    /// counts as close), and stops that compilation (an error) when it is
    /// [`LruVerdict::Clear`].
    fn probe_lru(&self, f: &sir::Function, cur: &Allocated) -> Result<(), Unsupported> {
        if LRU_PROBE.with(std::cell::Cell::get) != Some(LruVerdict::Pending) {
            return Ok(());
        }
        LRU_PROBE.with(|c| c.set(Some(LruVerdict::Far)));
        if cur.base.opt_size {
            return Ok(());
        }
        let alt = regalloc::with_lru_data(true, || {
            trial_ok(pipeline_and_allocate(&cur.base, &f.attrs))
        })?;
        let Some((mf, used)) = alt.filter(|(mf, _)| mf.insts != cur.mf.insts) else {
            return Ok(());
        };
        let saves = 2 * used
            .difference(&cur.used)
            .filter(|r| !regalloc::caller_saved(**r))
            .count() as u64;
        let (new, old) = (best_size(&mf) + saves, best_size(&cur.mf));
        let verdict = lru_confirmed(lru_verdict(new, old), cur.base.insts.len());
        if std::env::var_os("SHARC_CC_VARIANT_TRACE").is_some() {
            eprintln!(
                "probe lru {}: {new} vs {old} {verdict:?} ({} insts)",
                f.name,
                cur.base.insts.len()
            );
        }
        LRU_PROBE.with(|c| c.set(Some(verdict)));
        if verdict == LruVerdict::Close {
            orders::close_found();
        }
        if verdict == LruVerdict::Clear {
            return Err(Unsupported(LRU_CLEAR.into()));
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-220
    /// The variants of [`FnCompiler::allocate_variants`] after the first allocation: the
    /// chosen allocation first, then the runners-up of the hard-wired M and multiplier/ALU
    /// pair choices whose estimates were close ([`Choice::close`]), each with the later
    /// variants applied; crate::lib finishes them all and keeps the cheapest.
    fn later_variants(
        &self,
        f: &sir::Function,
        first: Allocated,
    ) -> Result<Vec<Allocated>, Unsupported> {
        let first = self.steered_variant(f, first)?;
        let first = self.rotated_variant(f, first)?;
        let mut out = Vec::new();
        for a in self.fixed_m_variant(f, first)? {
            let a = self.paired_variant(f, a)?;
            out.extend(self.mf_paired_variant(f, a)?);
        }
        Ok(out)
    }

    // TRLC-LINKS: REQ-TC-341
    /// `cur`, or the allocation of its code with multiplier/ALU pairs scheduled (crate::mfpair)
    /// when the finished code is estimated clearly faster ([`finished_size`],
    /// [`clearly_faster`]): a pulled-up partner
    /// lengthens a life, which can cost a spill or a split pair; the other one after it when
    /// the estimates are close ([`Choice::runners_up`]). `SHARC_CC_MFPAIR=0` never tries it,
    /// `=2` always takes it.
    fn mf_paired_variant(
        &self,
        f: &sir::Function,
        cur: Allocated,
    ) -> Result<Vec<Allocated>, Unsupported> {
        let knob = std::env::var("SHARC_CC_MFPAIR").ok();
        if knob.as_deref() == Some("0") || cur.base.opt_size || !mfpair::has_candidates(&cur.base) {
            return Ok(vec![cur]);
        }
        let ctx = replay_ctx(&cur.base) ^ cur.variant_bits();
        if replayed("mf", ctx) == Some(false) {
            return Ok(vec![cur]);
        }
        let alt = regalloc::with_m_rotation(cur.rotated, || {
            regalloc::with_steering(cur.steered, || {
                mfpair::with_pairing(true, || {
                    trial_ok(pipeline_and_allocate(&cur.base, &f.attrs))
                })
            })
        })?;
        let Some((mf, used)) = alt else {
            return Ok(vec![cur]);
        };
        let (new, old) = (finished_size(&mf, &used), finished_size(&cur.mf, &cur.used));
        let est = mfpair_better(&mf, &cur.mf, (knob.as_deref(), new, old));
        let choice = Choice {
            kind: "mf",
            name: &f.name,
            cost: (new, old),
            est,
            ctx: Some(ctx),
        };
        if std::env::var_os("SHARC_CC_MFPAIR_TRACE").is_some() {
            eprintln!(
                "{}: multiplier/ALU pair schedule {new} against {old}",
                f.name
            );
        }
        let alt = Allocated {
            mf,
            used,
            base: cur.base.clone(),
            ..cur
        };
        Ok(choice.runners_up(alt, cur))
    }

    // TRLC-LINKS: REQ-TC-053
    /// `cur`, or the allocation of its code with register-group preferences for the
    /// straight-line multiplier/ALU pairs (bundle::straight_prefs) when the finished code is
    /// estimated faster ([`finished_size`]): the preferences let the packer merge the pairs,
    /// but they also keep copies from being coalesced. Off by default: the packer merges
    /// only adjacent pairs, and so few are adjacent before scheduling that the variant
    /// measured at most 0.2 % (harmonizer port) for a second allocation of every function
    /// with pairs. `SHARC_CC_PAIR_PREFS=1` tries the variant, `=2` always takes it.
    fn paired_variant(&self, f: &sir::Function, cur: Allocated) -> Result<Allocated, Unsupported> {
        let knob = std::env::var("SHARC_CC_PAIR_PREFS").ok();
        if !matches!(knob.as_deref(), Some("1" | "2"))
            || cur.base.opt_size
            || bundle::straight_pairs(&cur.base).is_empty()
        {
            return Ok(cur);
        }
        let alt = regalloc::with_steering(cur.steered, || {
            bundle::with_pair_prefs(true, || {
                trial_ok(pipeline_and_allocate(&cur.base, &f.attrs))
            })
        })?;
        let Some((mf, used)) = alt else {
            return Ok(cur);
        };
        let better = knob.as_deref() == Some("2")
            || finished_size(&mf, &used) < finished_size(&cur.mf, &cur.used);
        if std::env::var_os("SHARC_CC_DUMP").is_some() {
            eprintln!(
                "{}: {} straight pairs, {} preferences, paired variant {}",
                f.name,
                bundle::straight_pairs(&cur.base).len(),
                mf.prefs.len(),
                if better { "taken" } else { "not taken" }
            );
        }
        Ok(if better {
            Allocated {
                base: cur.base,
                mf,
                used,
                steered: cur.steered,
                rotated: cur.rotated,
            }
        } else {
            cur
        })
    }

    // TRLC-LINKS: REQ-TC-096, REQ-TC-950, REQ-TC-1332
    /// `cur`, or the allocation of its code with modify registers rotated
    /// (regalloc::with_m_rotation) when that is estimated faster ([`best_size`], which
    /// prices DAG write-use stalls, plus the saves of the callee-saved registers it adds),
    /// for code with allocatable M registers. Each window of regalloc::ROTATE_WINDOWS is
    /// tried and the cheapest estimate kept (the widest on a tie): a wider window can take
    /// one more callee-saved register without a stall less in the loop. With
    /// [`rot_runners_up`], when the estimates are close ([`Choice::close`], or another window
    /// as close to the cheapest), the finished code decides ([`FnCompiler::finished_rotation`]):
    /// the rotation is chosen before the later passes, which can change the order.
    fn rotated_variant(&self, f: &sir::Function, cur: Allocated) -> Result<Allocated, Unsupported> {
        let ctx = replay_ctx(&cur.base) ^ u64::from(cur.steered);
        if replayed("rot", ctx) == Some(false) {
            return Ok(cur);
        }
        let mut tried = self.rotation_windows(f, &cur)?;
        // The cheapest, the widest window on a tie (the first of ROTATE_WINDOWS).
        let Some(at) = (0..tried.len()).min_by_key(|i| (tried[*i].0, *i)) else {
            return Ok(cur);
        };
        let (cost, window, a) = tried.swap_remove(at);
        let c = (cost, best_size(&cur.mf));
        let choice = Choice {
            kind: "rot",
            name: &f.name,
            cost: c,
            est: c.0 < c.1,
            ctx: Some(ctx),
        };
        let alt = cur.rotated_to(window, a);
        if !rot_runners_up() {
            return Ok(if choice.taken() { alt } else { cur });
        }
        // The other windows whose estimate is as close: their finished code can differ more
        // than the estimates do.
        let others: Vec<Allocated> = tried
            .into_iter()
            .filter(|t| estimates_close(t.0, cost))
            .map(|(_, w, a)| cur.rotated_to(w, a))
            .collect();
        let mut cands = choice.runners_up(alt, cur);
        cands.extend(others);
        self.finished_rotation(cands)
    }

    // TRLC-LINKS: REQ-TC-096, REQ-TC-950
    /// Each window of regalloc::ROTATE_WINDOWS that rotates something in `cur`'s code
    /// ([`FnCompiler::rotated_with`]): its estimate ([`best_size`] plus the save and restore
    /// per call of each callee-saved register the rotation adds, a DAG1 one through R2,
    /// frame::save_restore_cost), the window and the allocation.
    fn rotation_windows(
        &self,
        f: &sir::Function,
        cur: &Allocated,
    ) -> Result<Vec<(u64, usize, Alloc)>, Unsupported> {
        let saves = |used: &std::collections::BTreeSet<mir::Reg>| -> u64 {
            used.difference(&cur.used)
                .filter(|r| !regalloc::caller_saved(**r))
                .map(|r| frame::save_restore_cost(*r))
                .sum()
        };
        let mut tried = Vec::new();
        for window in regalloc::ROTATE_WINDOWS {
            let Some(a) = self.rotated_with(f, cur, window)? else {
                continue;
            };
            let c = best_size(&a.0) + saves(&a.1);
            if std::env::var_os("SHARC_CC_VARIANT_TRACE").is_some() {
                eprintln!("rotation window {window} {}: {c}", f.name);
            }
            tried.push((c, window, a));
        }
        Ok(tried)
    }

    // TRLC-LINKS: REQ-TC-1332
    /// The first of `cands` (the estimate's choice) or a close one whose code finishes
    /// clearly cheaper ([`plain_finished_cost`] beyond [`estimates_close`]: one
    /// finish each, without the stream variants of [`FnCompiler::finish_allocated`], which
    /// follow on the one kept, so a smaller difference is not one the finished code shows;
    /// rotary's 2156x tie, 13931 against 13933, sent the later choices 5.9 cycles a sample
    /// slower). One allocation goes on to the later variants: finishing every close
    /// rotation with all of them multiplied a function's allocations. A candidate with the
    /// same code as an earlier one ([`distinct`]) or whose finishing fails is left out,
    /// unless the failure is an observer's finding.
    fn finished_rotation(&self, cands: Vec<Allocated>) -> Result<Allocated, Unsupported> {
        let mut all = distinct(cands);
        if all.len() <= 1 {
            return all.pop().ok_or_else(|| Unsupported("no allocation".into()));
        }
        // Each candidate's finish on its own (crate::par::trials), taken in order as before.
        let hk = self.hk;
        let passive = hk.mir_passive();
        let idle = hooks::Active::default();
        let wide = all[0].base.insts.len() >= par::TRIALS_FROM;
        let mut costs = par::trials((wide, passive), &all, |a| {
            plain_finished_cost(if passive { &idle } else { hk }, a)
        });
        let at = cheapest_finished(&all, &mut costs)?;
        drop(costs);
        Ok(all.swap_remove(at))
    }

    // TRLC-LINKS: REQ-TC-096, REQ-TC-950
    /// The allocation of `cur`'s code with modify registers rotated within `window`
    /// (regalloc::with_m_rotation): allocated again for code with virtual M registers, else
    /// `cur`'s hard-wired delay-line taps rotated (regalloc::rotate_fixed_m); `None` when
    /// there is nothing to rotate.
    fn rotated_with(
        &self,
        f: &sir::Function,
        cur: &Allocated,
        window: usize,
    ) -> Result<Option<(MFunc, std::collections::BTreeSet<mir::Reg>)>, Unsupported> {
        let virtual_m = cur
            .base
            .vclass
            .iter()
            .any(|c| matches!(c, mir::Class::M1 | mir::Class::M2));
        regalloc::with_m_rotation(Some(window), || {
            if virtual_m {
                regalloc::with_steering(cur.steered, || {
                    trial_ok(pipeline_and_allocate(&cur.base, &f.attrs))
                })
            } else {
                let mut mf = cur.mf.clone();
                let mut used = cur.used.clone();
                Ok(regalloc::rotate_fixed_m(&mut mf, &mut used).then_some((mf, used)))
            }
        })
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-096, REQ-TC-220
    /// `cur`, or the allocation of its code with pointers steered by their accesses
    /// (regalloc::with_steering) when that is estimated faster ([`weighted_size`], which
    /// prices PM-bus accesses): a DSP struct's pointer in DAG2 makes every state access a
    /// PM-bus access.
    fn steered_variant(&self, f: &sir::Function, cur: Allocated) -> Result<Allocated, Unsupported> {
        let evict = !regalloc::steer_differs(&cur.base);
        if evict && !regalloc::try_dag2_eviction(&cur.base) {
            return Ok(cur);
        }
        let ctx = replay_ctx(&cur.base);
        if replayed("steer", ctx) == Some(false) {
            return Ok(cur);
        }
        let alt = regalloc::with_steering(true, || {
            trial_ok(pipeline_and_allocate(&cur.base, &f.attrs))
        })?;
        let taken = |mf: &MFunc| {
            let c = (weighted_size(mf), weighted_size(&cur.mf));
            Choice {
                kind: "steer",
                name: &f.name,
                cost: c,
                // A small spill saving may not cover new PM and DAG stalls.
                est: c.0 < c.1 && !(evict && estimates_close(c.0, c.1)),
                ctx: Some(ctx),
            }
            .taken()
        };
        Ok(match alt {
            Some((mf, used)) if taken(&mf) => Allocated {
                base: cur.base,
                mf,
                used,
                steered: true,
                rotated: cur.rotated,
            },
            _ => cur,
        })
    }

    // TRLC-LINKS: REQ-TC-096, REQ-TC-220
    /// `cur`, or the function selected with the index and step registers hard-wired to
    /// M4/M12 (the earlier scheme), when `cur.base` uses allocatable M registers and the
    /// hard-wired variant's allocation is estimated no slower than `cur.mf`
    /// ([`weighted_size`]); the other one after it when the estimates are close
    /// ([`Choice::runners_up`]: tape_echo 2146x's +0.3 % measured 17 % faster finished):
    /// allocatable M registers let a pipelined loop overlap its indexed accesses, which can
    /// push index registers into spills around the loop (a NAM layer measured 5 % slower),
    /// and only the real allocation shows it.
    fn fixed_m_variant(
        &self,
        f: &sir::Function,
        cur: Allocated,
    ) -> Result<Vec<Allocated>, Unsupported> {
        let virtual_m = cur
            .base
            .vclass
            .iter()
            .any(|c| matches!(c, mir::Class::M1 | mir::Class::M2));
        if !virtual_m {
            return Ok(vec![cur]);
        }
        let ctx = replay_ctx(&cur.base) ^ cur.variant_bits();
        if replayed("fixm", ctx) == Some(false) {
            return Ok(vec![cur]);
        }
        let Some(alt) = self.fixed_m_first(f, &cur.base)? else {
            return Ok(vec![cur]);
        };
        // Its delay-line taps may move to DAG2 (regalloc::private_taps), which steering
        // can use to keep a struct pointer in DAG1.
        let alt = self.steered_variant(f, alt)?;
        let alt = self.rotated_variant(f, alt)?;
        let c = (weighted_size(&alt.mf), weighted_size(&cur.mf));
        let choice = Choice {
            kind: "fixm",
            name: &f.name,
            cost: c,
            est: c.0 <= c.1,
            ctx: Some(ctx),
        };
        let base_ctx = replay_ctx(&cur.base);
        let out = choice.runners_up(alt, cur);
        record_merged(
            "fixm-base",
            base_ctx,
            (choice.taken_quiet(), choice.close()),
        );
        Ok(out)
    }

    // TRLC-LINKS: REQ-TC-053
    /// The first allocation of `f` selected with hard-wired modify registers (with `base`'s
    /// call clobbers and data symbols); None if it fails as a trial.
    fn fixed_m_first(
        &self,
        f: &sir::Function,
        base: &MFunc,
    ) -> Result<Option<Allocated>, Unsupported> {
        let mut alt = isel::with_fixed_m(true, || isel::select(self.m, f))?;
        alt.call_clobbers = base.call_clobbers.clone();
        alt.data_syms = base.data_syms.clone();
        prepare_allocation(&mut alt, f.values.contains(&sir::Type::F40));
        let got = trial_ok(pipeline_and_allocate(&alt, &f.attrs))?;
        Ok(got.map(|(mf, used)| Allocated {
            base: alt,
            mf,
            used,
            steered: false,
            rotated: None,
        }))
    }

    // TRLC-LINKS: REQ-TC-175, REQ-TC-053
    /// While replaying ([`replayed`]): when every hard-wired-M choice of `base` took the
    /// variant clearly ([`record_fixed_m`]), the variants of the hard-wired-M selection
    /// alone: the allocations of `base` itself (first, steered, rotated) would only be
    /// compared against and dropped. Not while the least-recently-freed probe waits for the
    /// first allocation ([`FnCompiler::probe_lru`]).
    fn replayed_fixed_m(
        &self,
        f: &sir::Function,
        base: &MFunc,
    ) -> Result<Option<Vec<Allocated>>, Unsupported> {
        let probing = LRU_PROBE.with(std::cell::Cell::get).is_some();
        if probing || replayed("fixm-base", replay_ctx(base)) != Some(true) {
            return Ok(None);
        }
        let Some(first) = self.fixed_m_first(f, base)? else {
            return Ok(None);
        };
        let a = self.steered_variant(f, first)?;
        let a = self.rotated_variant(f, a)?;
        let a = self.paired_variant(f, a)?;
        self.mf_paired_variant(f, a).map(Some)
    }
}

/// What the variant choices of a compilation do with the second region order
/// ([`FnCompiler::compile_press_choice`]): note them, or take the noted ones.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Replay {
    Record,
    Replay,
}

/// The noted choices of one function: by kind and place ([`replay_ctx`]), whether the
/// variant was taken and whether the call was close.
type Noted = std::collections::BTreeMap<(&'static str, u64), (bool, bool)>;

thread_local! {
    /// The mode of [`with_replay`] and the choices noted.
    static REPLAY: std::cell::RefCell<(Option<Replay>, Noted)> =
        const { std::cell::RefCell::new((None, Noted::new())) };
    /// The stream variant ([`StreamKind`]; None: none) the first full search of the function
    /// being compiled kept ([`stream_hint`]).
    static STREAM_HINT: std::cell::Cell<Option<Option<StreamKind>>> = const { std::cell::Cell::new(None) };
    /// While the first compilation of [`FnCompiler::compile_in_order`] runs (`Some`): the
    /// verdict on an allocation in least-recently-freed order ([`FnCompiler::probe_lru`]).
    static LRU_PROBE: std::cell::Cell<Option<LruVerdict>> = const { std::cell::Cell::new(None) };
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-220
/// `f` with the variant choices noted (`Replay::Record`: the first region order's
/// compilation) or taken as noted (`Replay::Replay`: the second's), or neither (None); the
/// noted choices are dropped after a replay.
fn with_replay<T>(mode: Option<Replay>, f: impl FnOnce() -> T) -> T {
    let old = REPLAY.with(|r| std::mem::replace(&mut r.borrow_mut().0, mode));
    let out = f();
    REPLAY.with(|r| {
        let mut r = r.borrow_mut();
        r.0 = old;
        if mode == Some(Replay::Replay) {
            r.1.clear();
        }
    });
    out
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-220
/// Whether the current compilation notes or replays variant choices ([`with_replay`]).
pub(crate) fn replaying() -> bool {
    REPLAY.with(|r| r.borrow().0.is_some())
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-220
/// Notes a choice of `kind` at `ctx`: (taken, close), while recording ([`with_replay`]).
fn record(kind: &'static str, ctx: u64, v: (bool, bool)) {
    orders::noted((false, kind, ctx, v));
    REPLAY.with(|r| {
        let mut r = r.borrow_mut();
        if r.0 == Some(Replay::Record) {
            r.1.insert((kind, ctx), v);
        }
    });
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-053
/// Notes a choice of `kind` at `ctx` like [`record`], made more than once there (the
/// hard-wired-M choice for every steered and rotated allocation of one selection,
/// [`FnCompiler::replayed_fixed_m`]): one that went otherwise than an earlier makes it close.
fn record_merged(kind: &'static str, ctx: u64, v: (bool, bool)) {
    orders::noted((true, kind, ctx, v));
    REPLAY.with(|r| {
        let mut r = r.borrow_mut();
        if r.0 != Some(Replay::Record) {
            return;
        }
        let e = r.1.entry((kind, ctx)).or_insert(v);
        if *e != v {
            *e = (e.0, true);
        }
    });
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-220
/// While replaying ([`with_replay`]): whether the noted choice of `kind` at `ctx` took the
/// variant, unless it was close (then both are compiled again) or not noted.
fn replayed(kind: &'static str, ctx: u64) -> Option<bool> {
    REPLAY.with(|r| {
        let r = r.borrow();
        if r.0 != Some(Replay::Replay) {
            return None;
        }
        let (taken, close) = *r.1.get(&(kind, ctx))?;
        (!close).then_some(taken)
    })
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-220
/// Where a variant choice is made: the selected function `base` and the allocator settings
/// (the same in both region orders' compilations: selection comes before the SIMD forms).
fn replay_ctx(base: &MFunc) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut h = std::collections::hash_map::DefaultHasher::new();
    format!("{base:?}").hash(&mut h);
    (
        regalloc::settings(),
        regalloc::shome_on(),
        regalloc::reserved(),
    )
        .hash(&mut h);
    h.finish()
}

// TRLC-LINKS: REQ-TC-175
/// Whether the second region order's compilation of `f` replays the first's variant choices:
/// from [`REPLAY_SIR_INSTS`] instructions on (`SHARC_CC_PRESS_REPLAY=0`: it searches them all
/// again).
fn replays(f: &sir::Function) -> bool {
    std::env::var_os("SHARC_CC_PRESS_REPLAY").is_none_or(|v| v != "0")
        && sir_insts(f) >= REPLAY_SIR_INSTS
}

// TRLC-LINKS: REQ-TC-175
/// The instructions of `f`'s blocks.
fn sir_insts(f: &sir::Function) -> usize {
    f.blocks.iter().map(|b| b.insts.len()).sum()
}

/// From how many `sir` instructions a function's second region order replays the first's
/// variant choices ([`with_replay`]): the Faust `compute` functions (a second full search
/// doubled their compile time); smaller functions search both.
const REPLAY_SIR_INSTS: usize = 400;

// TRLC-LINKS: REQ-TC-462, REQ-TC-468
/// For a function of at least [`STREAM_HINT_INSTS`] instructions, the stream variant the first
/// full search kept (None: none): later allocations of the function (runners-up, the other
/// register order or region order) try only that one. `SHARC_CC_STREAM_HINT=0` searches all.
fn stream_hint(base: &MFunc) -> Option<Option<StreamKind>> {
    if base.insts.len() < STREAM_HINT_INSTS
        || std::env::var_os("SHARC_CC_STREAM_HINT").is_some_and(|v| v == "0")
    {
        return None;
    }
    orders::hint_wait();
    STREAM_HINT.with(std::cell::Cell::get)
}

// TRLC-LINKS: REQ-TC-462, REQ-TC-468
/// Notes the stream variant a full search (`searched`) of `base`'s allocation kept
/// ([`stream_hint`]).
fn set_stream_hint(base: &MFunc, won: Option<StreamKind>, searched: bool) {
    if searched && base.insts.len() >= STREAM_HINT_INSTS {
        STREAM_HINT.with(|h| h.set(Some(won)));
        orders::hint_set(Some(won));
    }
}

/// From how many instructions (before allocation) a function's chain with S-register homes
/// is first tried on its first allocation ([`FnCompiler::homes_change_nothing`]).
const SHOME_FIRST_INSTS: usize = 1000;

/// From how many instructions (before allocation) a function's later stream searches follow
/// the first ([`stream_hint`]).
const STREAM_HINT_INSTS: usize = 1000;

// TRLC-LINKS: REQ-TC-175, REQ-TC-541
/// The register order [`FnCompiler::compile_both_orders`] takes without a probe (true:
/// least-recently-freed): `SHARC_CC_LRU_DATA` (`knob`) 0 or 1, else a replayed clear
/// verdict ([`replayed`]).
fn lru_forced(knob: Option<&str>) -> Option<bool> {
    match knob {
        Some(k @ ("0" | "1")) => Some(k == "1"),
        _ => replayed("lru-probe", 0),
    }
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-541
/// Notes the probe's `verdict` ([`record`]): taken when clear, close when close.
fn record_lru(verdict: Option<LruVerdict>) {
    if let Some(v) = verdict {
        let noted = (v == LruVerdict::Clear, v == LruVerdict::Close);
        record("lru-probe", 0, noted);
    }
}

/// The error that stops a compilation in allocation order once least-recently-freed order
/// is [`LruVerdict::Clear`] ([`FnCompiler::probe_lru`]).
const LRU_CLEAR: &str = "least-recently-freed order clearly cheaper";

/// What a first allocation in least-recently-freed order says ([`lru_verdict`]); `Pending`
/// until [`FnCompiler::probe_lru`] has run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LruVerdict {
    Pending,
    /// Compile in that order only.
    Clear,
    /// Compile both ways and compare the finished code.
    Close,
    /// Keep allocation order.
    Far,
}

// TRLC-LINKS: REQ-TC-052
/// The verdict on a first allocation in least-recently-freed order estimated at `new`
/// against `old` (allocation order): `Clear` at [`LRU_CLEAR_PER_10K`] per 10 000 below or
/// more, `Far` beyond [`LRU_MARGIN_PERMILLE`] per mille above, else `Close`. On the 8 Faust
/// bench/CPU pairs the finished code confirmed every first allocation from -0.19 % down
/// (trk, shimmer, tape_echo 2156x, rotary 2156x) and tape_echo 2146x's +2.5 % (finished
/// +2.8 %, measured +0.6 %); close: rotary 2146x's +0.15 % (finished -2.1 %, measured
/// 10 c/s faster).
fn lru_verdict(new: u64, old: u64) -> LruVerdict {
    let (new, old) = (u128::from(new), u128::from(old));
    if new * 10_000 <= old * u128::from(10_000 - LRU_CLEAR_PER_10K) {
        LruVerdict::Clear
    } else if new * 1000 <= old * u128::from(1000 + LRU_MARGIN_PERMILLE) {
        LruVerdict::Close
    } else {
        LruVerdict::Far
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-220
/// `verdict` on a first allocation of a function of `insts` instructions, with a clear verdict
/// for a function below [`LRU_CONFIRM_INSTS`] instructions made close: the finished code
/// decides. The first allocation's estimate is off by more than the clear margin in small
/// functions too (an application's delay function: first allocation -0.72 %, finished +2.2 %, its WCET
/// entry bound +30 cycles), and a second finishing costs little there; the Faust `compute`
/// functions (about 1900 instructions) keep the single compilation.
fn lru_confirmed(verdict: LruVerdict, insts: usize) -> LruVerdict {
    if verdict == LruVerdict::Clear && insts < LRU_CONFIRM_INSTS {
        LruVerdict::Close
    } else {
        verdict
    }
}

/// Below how many instructions (before allocation) a function's clear [`lru_verdict`] is
/// confirmed on the finished code ([`lru_confirmed`]).
const LRU_CONFIRM_INSTS: usize = 1000;

/// How far (per mille) a first allocation in least-recently-freed order may be estimated
/// above allocation order and still be finished ([`lru_verdict`]).
const LRU_MARGIN_PERMILLE: u64 = 10;

/// How far (per 10 000) a first allocation in least-recently-freed order must be estimated
/// below allocation order to be taken without finishing both ([`lru_verdict`]).
/// Every first allocation from -0.19 % down was confirmed by the finished code (shimmer 2146x
/// -0.19 %: finished -2.3 %, measured -19 c/s); shimmer 2146x compiled both ways took 2.3x
/// the single compilation's time. Below [`LRU_CONFIRM_INSTS`] instructions the finished code
/// decides anyway ([`lru_confirmed`]): without that, this margin raised the firmware's
/// `cab_1024` WCET entry bound by 26 cycles.
const LRU_CLEAR_PER_10K: u64 = 15;

/// How close (per mille) the estimates of a variant and the allocation it would replace
/// must be for both to be finished and compared on the finished code ([`Choice::close`]).
const RUNNER_UP_PERMILLE: u64 = 10;

/// How much cheaper (per mille of [`ordered_cost`]) the finished code with the pressure-aware
/// region order must be to be kept over the interleaved order. Measured on the Faust benches
/// (estimate of press against interleave, then simulated comp c/s): trk 2146x -5.2 per mille
/// (-9.9 c/s), trk 2156x -0.9 (+0.9 c/s), rotary 2146x -1.5 (+3.1 c/s), rotary 2156x +3.3
/// (+2.0 c/s): below about 3 per mille the estimate does not tell the faster order.
const PRESS_MARGIN_PERMILLE: u64 = 3;

// TRLC-LINKS: REQ-TC-175, REQ-TC-341
/// Whether finished code costing `pressed` (pressure-aware region order) is more than
/// [`PRESS_MARGIN_PERMILLE`] cheaper than `plain` (interleaved order).
fn press_clearly_cheaper(pressed: u64, plain: u64) -> bool {
    u128::from(pressed) * u128::from(1000 + PRESS_MARGIN_PERMILLE) < u128::from(plain) * 1000
}

// TRLC-LINKS: REQ-TC-1332, REQ-TC-1335
/// Whether a close rotation choice keeps the other allocation as a runner-up
/// (`SHARC_CC_ROT_CLOSE`; on by default, REQ-TC-1335).
fn rot_runners_up() -> bool {
    sir::clock::settings::switch_on("SHARC_CC_ROT_CLOSE")
}

// TRLC-LINKS: REQ-TC-220, REQ-TC-175
/// Whether the estimates `new` and `old` are within [`RUNNER_UP_PERMILLE`] per mille of
/// `old`: only the finished code can tell them apart, and a replay makes the choice again.
fn estimates_close(new: u64, old: u64) -> bool {
    let (new, old) = (u128::from(new), u128::from(old));
    new.abs_diff(old) * 1000 <= old * u128::from(RUNNER_UP_PERMILLE)
}

/// The choice of a variant of a function: its kind, the function's name, the estimates
/// (variant, current) and whether the estimates take it.
struct Choice<'a> {
    kind: &'static str,
    name: &'a str,
    cost: (u64, u64),
    est: bool,
    /// Where the choice is made ([`replay_ctx`]), for a choice the second region order's
    /// compilation may replay ([`replayed`]).
    ctx: Option<u64>,
}

impl Choice<'_> {
    // TRLC-LINKS: REQ-TC-053
    /// Whether `SHARC_CC_VARIANT_FORCE` (`kind=0|1,...`) forces the variant in or out.
    fn forced(&self) -> Option<bool> {
        let env = std::env::var("SHARC_CC_VARIANT_FORCE").ok().and_then(|v| {
            v.split(',').find_map(|kv| {
                let x = kv.strip_prefix(self.kind)?.strip_prefix('=')?;
                Some(x == "1")
            })
        });
        env.or_else(|| replayed(self.kind, self.ctx?))
    }

    // TRLC-LINKS: REQ-TC-220
    /// Whether the estimates are within [`RUNNER_UP_PERMILLE`] per mille of each other and
    /// the choice is not forced: then only the finished code can tell.
    fn close(&self) -> bool {
        self.forced().is_none() && estimates_close(self.cost.0, self.cost.1)
    }

    // TRLC-LINKS: REQ-TC-220
    /// `alt` if the variant is taken ([`Choice::taken`]), else `cur`; followed by the other
    /// one when the estimates are [`Choice::close`].
    fn runners_up<T>(&self, alt: T, cur: T) -> Vec<T> {
        let (first, second) = if self.taken() { (alt, cur) } else { (cur, alt) };
        if self.close() {
            vec![first, second]
        } else {
            vec![first]
        }
    }

    // TRLC-LINKS: REQ-TC-053
    /// [`Choice::taken`] without noting or printing it.
    fn taken_quiet(&self) -> bool {
        self.forced().unwrap_or(self.est)
    }

    // TRLC-LINKS: REQ-TC-053
    /// Whether the variant is taken: [`Choice::est`] unless `SHARC_CC_VARIANT_FORCE`
    /// (`kind=0|1,...`) forces it; printed with `SHARC_CC_VARIANT_TRACE` (measurements of
    /// the estimates against the simulator).
    fn taken(&self) -> bool {
        let taken = self.taken_quiet();
        if let Some(ctx) = self.ctx {
            record(self.kind, ctx, (taken, self.close()));
        }
        if std::env::var_os("SHARC_CC_VARIANT_TRACE").is_some() {
            let (Choice { kind, name, .. }, (new, old)) = (self, self.cost);
            eprintln!(
                "variant {kind} {name}: {new} vs {old} est {} taken {taken}",
                self.est
            );
        }
        taken
    }
}

// TRLC-LINKS: REQ-TC-222
/// A function with the `interrupt` attribute must not call functions.
fn check_interrupt_calls(base: &MFunc) -> Result<(), Unsupported> {
    let calls = base
        .insts
        .iter()
        .any(|i| matches!(i, mir::MI::Call(_) | mir::MI::CallInd(_)));
    if (base.interrupt || base.fast_interrupt) && calls {
        return Err(Unsupported(format!(
            "{}: an interrupt handler with the interrupt attribute cannot call functions (also \
             run-time helpers such as integer division): it does not keep every register that \
             they may change; install an ordinary function with sharc_install_isr instead",
            base.name
        )));
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-091
/// The clean-ups of a selected function before allocation. `f40`: it computes with 40-bit
/// values, so its RND32 switches are placed over the whole function (crate::rndmode); the
/// windows of inline `float` divisions alone are only joined.
fn prepare_allocation(base: &mut MFunc, f40: bool) {
    if !sched::px_in_order() {
        pxfwd::run(base);
    }
    peep::dce(base);
    if !(f40 && rndmode::place(base)) {
        peep::merge_rnd40(base);
    }
    window::argument_windows(base);
    // DAG registers never the data of a same-DAG access (dagsplit).
    dagsplit::split(base);
    // Under -finternal-pointers, silicon still needs known external pointers even when
    // no SIMD trial runs (including -O0). Otherwise it treats all pointers as external.
    if base.places.as_ref().is_some_and(|p| p.assume_internal) {
        base.far = extmem::far_pointers(base);
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-096, REQ-TC-171, REQ-TC-335, REQ-TC-386, REQ-TC-222, REQ-TC-232
// ENGMODEL-LINKS: STATE-CCF-FINISHING, STATE-CCF-UNSUPPORTED, TR-CCF-CHECKED, TR-CCF-CHECK-FAILED, EVT-SM-CCF-CHECKED
/// The passes after allocation (frame, peepholes, bundling, delay slots, loops) and the
/// final checks of an allocated function using the registers `used`.
fn finish_function(
    hk: &hooks::Active,
    mf: MFunc,
    used: &std::collections::BTreeSet<mir::Reg>,
) -> Result<MFunc, Unsupported> {
    let done = finish_passes(hk, mf.clone(), used)?;
    if !loop_pm_accesses(&done) {
        return Ok(done);
    }
    // Slot filling and index windows move code: a PM-bus access may land in a crowded
    // cache set. Each order without them is tried, and the cheapest (estimated on the
    // emitted word offsets) is kept, the default on a tie.
    let mut best = (ordered_cost(&done), done);
    // Each order on its own (crate::par::trials), taken in order as before.
    let passive = hk.mir_passive();
    let idle = hooks::Active::default();
    let ways = finish_variants(&mf, used);
    let wide = mf.insts.len() >= par::TRIALS_FROM;
    let alts = par::trials((wide, passive), &ways, |&(fill, windows)| {
        let hk = if passive { &idle } else { hk };
        slotfill::with_slotfill(fill, || {
            window::with_windows(windows, || finish_passes(hk, mf.clone(), used))
        })
    });
    for alt in alts {
        let alt = alt?;
        let cost = ordered_cost(&alt);
        if cost < best.0 {
            best = (cost, alt);
        }
    }
    Ok(best.1)
}

// TRLC-LINKS: REQ-TC-468
/// `mf` (with its registers `used`) finished ([`finish_function`]); None (printed with `SHARC_CC_CSTREAM_TRACE`, as
/// `what`) when a pass refuses it, an error when an observer finds a problem
/// ([`hooks::is_finding`]): a validator's finding is never dropped with the variant.
fn finished_variant(
    hk: &hooks::Active,
    (mf, used): (MFunc, &std::collections::BTreeSet<mir::Reg>),
    what: &str,
) -> Result<Option<MFunc>, Unsupported> {
    match finish_function(hk, mf, used) {
        Ok(done) => Ok(Some(done)),
        Err(e) if hooks::is_finding(&e.0) => Err(e),
        Err(e) => {
            if std::env::var_os("SHARC_CC_CSTREAM_TRACE").is_some() {
                eprintln!("{what}: {e}");
            }
            Ok(None)
        }
    }
}

// TRLC-LINKS: REQ-TC-462, REQ-TC-463, REQ-TC-335
/// The cost of stream variant `i` (finished as `done`, named `what`): [`ordered_cost`],
/// printed with `SHARC_CC_CSTREAM_TRACE`; 0 when that is `force` or `force<i>` (the variant
/// is kept; measurements).
fn variant_cost(done: &MFunc, what: &str, i: usize) -> u64 {
    let cost = ordered_cost(done);
    let Ok(trace) = std::env::var("SHARC_CC_CSTREAM_TRACE") else {
        return cost;
    };
    eprintln!("{what}: {cost}");
    if trace == "force" || trace == format!("force{i}") {
        0
    } else {
        cost
    }
}

/// A stream variant: the constant stream mode (crate::cstream), frame streams
/// (crate::fstream) and struct streams (crate::sstream).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct StreamKind {
    mode: Option<cstream::Mode>,
    frame: bool,
    strukt: bool,
}

// TRLC-LINKS: REQ-TC-462, REQ-TC-463, REQ-TC-535
/// The stream variants tried for the allocation `mf`: each constant stream mode
/// (crate::cstream) alone and, when frame streams apply (crate::fstream), with them and
/// without constant streams (`SHARC_CC_FSTREAM=only`: only those with frame streams, for
/// measurements); when struct streams apply (crate::sstream), each of those and none with
/// them too (`SHARC_CC_SSTREAM=only`: only those).
fn stream_kinds(mf: &MFunc) -> Vec<StreamKind> {
    let modes: Vec<cstream::Mode> = if cstream::enabled() && cstream::applicable(mf) {
        cstream::modes()
    } else {
        Vec::new()
    };
    let frame = fstream::enabled() && fstream::applicable(mf);
    let only = std::env::var("SHARC_CC_FSTREAM").as_deref() == Ok("only");
    let kind = |mode, frame| StreamKind {
        mode,
        frame,
        strukt: false,
    };
    let mut out: Vec<StreamKind> = if only {
        Vec::new()
    } else {
        modes.iter().map(|m| kind(Some(*m), false)).collect()
    };
    if frame {
        out.extend(modes.iter().map(|m| kind(Some(*m), true)));
        out.push(kind(None, true));
    }
    with_struct_kinds(mf, out)
}

// TRLC-LINKS: REQ-TC-535
/// `kinds` and, when struct streams apply to `mf` (crate::sstream), the plain allocation and
/// each of `kinds` with struct streams.
fn with_struct_kinds(mf: &MFunc, mut kinds: Vec<StreamKind>) -> Vec<StreamKind> {
    if !sstream::tried() || !sstream::applicable(mf) {
        return kinds;
    }
    let only = std::env::var("SHARC_CC_SSTREAM").as_deref() == Ok("only");
    let base = StreamKind {
        mode: None,
        frame: false,
        strukt: false,
    };
    let with: Vec<StreamKind> = std::iter::once(base)
        .chain(kinds.iter().copied())
        .map(|k| StreamKind { strukt: true, ..k })
        .collect();
    if only {
        kinds.clear();
    }
    kinds.extend(with);
    kinds
}

// TRLC-LINKS: REQ-TC-335
/// The (slot filling, index windows) settings [`finish_function`] tries besides the default:
/// each one that is on, turned off.
fn finish_variants(mf: &MFunc, used: &std::collections::BTreeSet<mir::Reg>) -> Vec<(bool, bool)> {
    let fill = [slotfill::enabled(), false];
    let windows = [!window_regs(mf, used).is_empty(), false];
    let mut out: Vec<(bool, bool)> = fill
        .iter()
        .flat_map(|f| windows.iter().map(move |w| (*f, *w)))
        .collect();
    out.sort();
    out.dedup();
    out.retain(|v| *v != (fill[0], windows[0]));
    out
}

// TRLC-LINKS: REQ-TC-461
/// The objects of `m` in a default data section ([`mir::MFunc::data_syms`]).
fn default_section_objects(m: &Module) -> std::collections::BTreeMap<String, bool> {
    m.globals
        .iter()
        .filter(|g| g.section.is_none())
        .map(|g| (g.name.clone(), g.space == Space::Pm))
        .collect()
}

// TRLC-LINKS: REQ-TC-335
/// Whether a loop of `mf` accesses data over the PM bus.
fn loop_pm_accesses(mf: &MFunc) -> bool {
    let g = regalloc::cfg(mf);
    regalloc::natural_loops(&g).iter().any(|(_, blocks)| {
        blocks
            .iter()
            .any(|b| (g.blocks[*b].0..g.blocks[*b].1).any(|k| is_pm_access(&mf.insts[k])))
    })
}

// TRLC-LINKS: REQ-TC-1332
/// [`FnCompiler::finished_rotation`]'s choice among `all` by their finished `costs` (in
/// order): the first, or a later one clearly cheaper than the best so far; a finish that
/// failed is left out, an observer's finding is the error.
fn cheapest_finished(
    all: &[Allocated],
    costs: &mut dyn Iterator<Item = Result<Option<u64>, Unsupported>>,
) -> Result<usize, Unsupported> {
    let first = costs.next().expect("a cost per candidate")?;
    let mut best = (0, first.unwrap_or(u64::MAX));
    for (k, a) in all.iter().enumerate().skip(1) {
        let Some(c) = costs.next().expect("a cost per candidate")? else {
            continue;
        };
        if std::env::var_os("SHARC_CC_VARIANT_TRACE").is_some() {
            eprintln!("rotation runner-up {}: {c} vs {}", a.base.name, best.1);
        }
        if c < best.1 && !estimates_close(c, best.1) {
            best = (k, c);
        }
    }
    Ok(best.0)
}

// TRLC-LINKS: REQ-TC-1332
/// [`ordered_cost`] of `a` finished (its constant pool, finish_function) without the
/// stream variants; None when finishing fails, an error when the failure is an
/// observer's finding (`hk`'s).
fn plain_finished_cost(hk: &hooks::Active, a: &Allocated) -> Result<Option<u64>, Unsupported> {
    let (mut mf, mut used) = (a.mf.clone(), a.used.clone());
    constant_pool(&mut mf, &mut used);
    match finish_function(hk, mf, &used) {
        Ok(done) => Ok(Some(ordered_cost(&done))),
        Err(e) if hooks::is_finding(&e.0) => Err(e),
        Err(_) => Ok(None),
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-096, REQ-TC-171
/// The passes of [`finish_function`].
fn finish_passes(
    hk: &hooks::Active,
    mf: MFunc,
    used: &std::collections::BTreeSet<mir::Reg>,
) -> Result<MFunc, Unsupported> {
    if !hk.mir_passive() {
        return finish_passes_fresh(hk, mf, used);
    }
    let key = format!(
        "{mf:?}{used:?}{:?}",
        (
            (slotfill::enabled(), window::enabled(), sstream::enabled()),
            (
                regalloc::settings(),
                regalloc::reserved(),
                regalloc::shome_on()
            ),
            (
                mfpair::pairing_on(),
                bundle::pair_prefs_on(),
                regalloc::region_remat()
            ),
        )
    );
    slptrial::finished(key, || finish_passes_fresh(hk, mf, used))
}

// TRLC-LINKS: REQ-TC-1563, REQ-TC-1564
/// The stages for the 40-bit moves of allocated code: repeated moves through PX are
/// dropped, then the straight-line runs with such moves are scheduled.
fn px_stages(hk: &hooks::Active, mf: &mut MFunc) -> Result<(), Unsupported> {
    hk.mir_stage("px_forward", mf, pxfwd::run)
        .map_err(Unsupported)?;
    hk.mir_stage("px_runs", mf, sched::px_runs)
        .map_err(Unsupported)
}

// TRLC-LINKS: REQ-TC-096, REQ-TC-1620
/// Legalizes pointers set up by `frame` and later stages, even without optimisation.
fn modify_stage(hk: &hooks::Active, mf: &mut MFunc) -> Result<(), Unsupported> {
    if !target::cpu().has_modify_to() {
        hk.mir_stage("modify_in_place", mf, regalloc::split_cross_dag_modifies)
            .map_err(Unsupported)?;
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-096, REQ-TC-171, REQ-TC-335, REQ-TC-386, REQ-TC-222, REQ-TC-232
/// [`finish_passes`] made afresh.
fn finish_passes_fresh(
    hk: &hooks::Active,
    mut mf: MFunc,
    used: &std::collections::BTreeSet<mir::Reg>,
) -> Result<MFunc, Unsupported> {
    volorder::check_stores(&mf).map_err(Unsupported)?;
    hk.mir_stage("anchors", &mut mf, anchor::reuse)
        .map_err(Unsupported)?;
    let sregs = struct_stream_regs(&mf, used);
    let mut used = used.clone();
    used.extend(sregs.iter().copied());
    let wins = window_regs_with(&mf, &used, &sregs);
    used.extend(wins.iter().copied());
    frame_stages(hk, &mut mf, (&used, &sregs, &wins))?;
    hk.mir_stage("fold_dag", &mut mf, dagsplit::fold)
        .map_err(Unsupported)?;
    hk.mir_stage("peep", &mut mf, peep::run)
        .map_err(Unsupported)?;
    px_stages(hk, &mut mf)?;
    modify_stage(hk, &mut mf)?;
    hk.mir_stage("branch_layout", &mut mf, branch::layout)
        .map_err(Unsupported)?;
    hk.run_mir(hooks::Point::AfterPeep, &mut mf)
        .map_err(Unsupported)?;
    hk.mir_stage("fold_post_modify", &mut mf, peep::fold_post_modify)
        .map_err(Unsupported)?;
    let early = early_dagdist_pays(&mf);
    dagdist::with_early(early, || dag_and_pack(hk, &mut mf))?;
    last_stages(hk, &mut mf)?;
    // Not a hook stage: the MIR validator's SIMD model knows no filled toggles.
    modefill::run(&mut mf);
    finish_checks(&mut mf)?;
    Ok(mf)
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-096, REQ-TC-171, REQ-TC-335
/// The frame, and the streams and windows that take registers `used` counts with it.
fn frame_stages(
    hk: &hooks::Active,
    mf: &mut MFunc,
    (used, sregs, wins): (
        &std::collections::BTreeSet<mir::Reg>,
        &[mir::Reg],
        &[mir::Reg],
    ),
) -> Result<(), Unsupported> {
    hk.mir_stage("frame", mf, |mf| frame::finish(mf, used))
        .map_err(Unsupported)?;
    hk.mir_stage("fstream", mf, fstream::apply)
        .map_err(Unsupported)?;
    if !sregs.is_empty() {
        hk.mir_stage("sstream", mf, |mf| sstream::apply(mf, sregs))
            .map_err(Unsupported)?;
    }
    hk.mir_stage("windows", mf, |mf| window::apply(mf, wins))
        .map_err(Unsupported)
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-386, REQ-TC-232
/// The stages after packing: delay slots, the function's entry and its return.
fn last_stages(hk: &hooks::Active, mf: &mut MFunc) -> Result<(), Unsupported> {
    hk.mir_stage("drop_empty_simd", mf, peep::drop_empty_simd)
        .map_err(Unsupported)?;
    hk.mir_stage("fill_delay_slots", mf, peep::fill_delay_slots)
        .map_err(Unsupported)?;
    hk.mir_stage("fill_from_target", mf, branch::fill_from_target)
        .map_err(Unsupported)?;
    if target::five_stage() && !mf.opt_size && !mf.external_code {
        branch::sink_entry_constants(mf);
        branch::share_dag_setup(mf);
        branch::copy_prefix(mf);
    }
    hk.mir_stage("finish_loops", mf, peep::finish_loops)
        .map_err(Unsupported)?;
    if target::five_stage() {
        hk.mir_stage("pack_entry_zero", mf, frame::pack_entry_zero)
            .map_err(Unsupported)?;
    }
    hk.mir_stage("return_address", mf, frame::hoist_return_address)
        .map_err(Unsupported)
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-091, REQ-TC-222, REQ-TC-386, REQ-TC-1620
/// Mandatory silicon workarounds, legality checks and fast-interrupt register rewriting
/// after all finishing passes, at every optimisation level.
fn finish_checks(mf: &mut MFunc) -> Result<(), Unsupported> {
    silicon::run(mf);
    bundle::check(mf).map_err(Unsupported)?;
    simd::check_stack_free(mf).map_err(Unsupported)?;
    loopcheck::check(mf).map_err(Unsupported)?;
    loopcheck::check_abi(mf).map_err(Unsupported)?;
    loopcheck::check_modifies(mf).map_err(Unsupported)?;
    endcheck::check(mf).map_err(Unsupported)?;
    volorder::check(mf).map_err(Unsupported)?;
    if mf.fast_interrupt {
        frame::fast_interrupt_registers(mf)?;
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-341
/// Whether the multiplier/ALU pair schedule `mf` beats `cur` (only when it actually forms
/// more pairs, unless forced by `SHARC_CC_MFPAIR=2`).
fn mfpair_better(mf: &MFunc, cur: &MFunc, (knob, new, old): (Option<&str>, u64, u64)) -> bool {
    let paired = mfpair::realized(mf) > mfpair::realized(cur);
    knob == Some("2") || (paired && clearly_faster(new, old))
}

// TRLC-LINKS: REQ-TC-334
/// The spare index registers the index windows (crate::window) of `mf` would use, from a
/// trial of its finished frame.
fn window_regs(mf: &MFunc, used: &std::collections::BTreeSet<mir::Reg>) -> Vec<mir::Reg> {
    window_regs_with(mf, used, &[])
}

// TRLC-LINKS: REQ-TC-334, REQ-TC-535
/// [`window_regs`] after the struct streams with registers `sregs` (crate::sstream), which
/// take the far accesses they reach first.
fn window_regs_with(
    mf: &MFunc,
    used: &std::collections::BTreeSet<mir::Reg>,
    sregs: &[mir::Reg],
) -> Vec<mir::Reg> {
    if !window::enabled() {
        return Vec::new();
    }
    let mut trial = mf.clone();
    frame::finish(&mut trial, used);
    sstream::apply(&mut trial, sregs);
    window::wanted(&trial, used)
}

// TRLC-LINKS: REQ-TC-546
/// The DAG1 index register to keep free in allocation when struct streams would apply to the
/// allocated `mf` (with its constant pool; registers `used`) but no register is free for them
/// (crate::sstream; `SHARC_CC_SSTREAM_RESERVE=0` turns this off): the one of the stream's
/// candidates the allocator takes last.
fn stream_register_short(
    mf: &MFunc,
    used: &std::collections::BTreeSet<mir::Reg>,
) -> Option<mir::Reg> {
    let off = std::env::var("SHARC_CC_SSTREAM_RESERVE").as_deref() == Ok("0");
    if off || !sstream::tried() || !sstream::planned(mf) {
        return None;
    }
    let free = sstream::with_struct_streams(true, || struct_stream_regs(mf, used));
    // Any of the stream's candidates measured the same (tape_echo, shimmer: I0, I2-I5).
    free.is_empty().then_some(mir::Reg::I(5))
}

// TRLC-LINKS: REQ-TC-535
/// The spare registers the struct streams of `mf` would take (crate::sstream, on a trial of
/// its finished frame); empty unless they are on.
fn struct_stream_regs(mf: &MFunc, used: &std::collections::BTreeSet<mir::Reg>) -> Vec<mir::Reg> {
    if !sstream::enabled() {
        return Vec::new();
    }
    let mut trial = mf.clone();
    frame::finish(&mut trial, used);
    sstream::wanted(&trial)
}

// TRLC-LINKS: REQ-TC-096, REQ-TC-538
/// crate::dagdist before packing (the packer then pairs the new neighbours), bundling, and
/// dagdist again after it (a packed `compute, M4 = R` may close a gap again).
fn dag_and_pack(hk: &hooks::Active, mf: &mut MFunc) -> Result<(), Unsupported> {
    hk.mir_stage("dagdist", mf, dagdist::run)
        .map_err(Unsupported)?;
    hk.mir_stage("bundle_finalize", mf, bundle::finalize)
        .map_err(Unsupported)?;
    hk.mir_stage("pack", mf, peep::pack).map_err(Unsupported)?;
    hk.mir_stage("slotfill", mf, slotfill::run)
        .map_err(Unsupported)?;
    hk.mir_stage("pmcache", mf, slotfill::balance_pm_cache)
        .map_err(Unsupported)?;
    hk.mir_stage("postsched", mf, postsched::run)
        .map_err(Unsupported)?;
    hk.mir_stage("dagdist", mf, dagdist::run)
        .map_err(Unsupported)
}

// TRLC-LINKS: REQ-TC-096
/// Whether crate::dagdist moving index and modify register writes up
/// (dagdist::with_early) gives `mf` a lower estimate ([`weighted_size`]).
fn early_dagdist_pays(mf: &MFunc) -> bool {
    let (plain, early) = sizes_both_ways(mf);
    early < plain
}

// TRLC-LINKS: REQ-TC-096
/// The lower [`weighted_size`] of `mf` with and without early DAG writes
/// (dagdist::with_early), as the function will be finished.
fn best_size(mf: &MFunc) -> u64 {
    let (plain, early) = sizes_both_ways(mf);
    plain.min(early)
}

// TRLC-LINKS: REQ-TC-096
/// [`weighted_size`] of `mf` without and with early DAG writes (dagdist::with_early). When
/// early writes change neither of the estimate's two crate::dagdist runs, the two estimates
/// are one ([`early_changes_nothing`]): the passes in between do not depend on the setting.
fn sizes_both_ways(mf: &MFunc) -> (u64, u64) {
    let key = format!("{mf:?}{:?}", (slotfill::enabled(), "both"));
    let same = slptrial::sized(key, || early_changes_nothing(mf).unwrap_or(u64::MAX));
    if same != u64::MAX {
        return (same, same);
    }
    (
        weighted_size(mf),
        dagdist::with_early(true, || weighted_size(mf)),
    )
}

// TRLC-LINKS: REQ-TC-096
/// [`weighted_size_fresh`] of `mf` if early DAG writes leave both crate::dagdist runs of the
/// estimate unchanged (then it is the estimate both ways), else None.
fn early_changes_nothing(mf: &MFunc) -> Option<u64> {
    let mut plain = mf.clone();
    let _ = cpool::pool(&mut plain, "cost");
    dagsplit::fold(&mut plain);
    dagdist_both_ways(&mut plain)?;
    peep::pack(&mut plain);
    slotfill::with_quick(|| slotfill::run(&mut plain));
    postsched::run(&mut plain);
    dagdist_both_ways(&mut plain)?;
    Some(ordered_cost(&plain))
}

// TRLC-LINKS: REQ-TC-096
/// Runs crate::dagdist on `mf` without early DAG writes; None if with them it would order
/// the instructions otherwise.
fn dagdist_both_ways(mf: &mut MFunc) -> Option<()> {
    let mut early = mf.clone();
    dagdist::with_early(false, || dagdist::run(mf));
    dagdist::with_early(true, || dagdist::run(&mut early));
    (early.insts == mf.insts).then_some(())
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-096
/// Estimated cycles of an allocated function, counted on a copy finished as far as the
/// cost shows: the constant pool (crate::cpool, which needs a free DAG1 register),
/// dagsplit::fold (which merges a pointer load and its move when the pointer and the
/// address are in different DAGs), crate::dagdist and packing (peep::pack). Its instructions
/// weighted by their estimated executions (regalloc::frequencies), plus
/// - one per PM-bus data access whose conflict the instruction cache does not hold
///   ([`pm_cached`], PGR 2-10);
/// - the stall of an index or modify register used for addressing in the next instruction
///   (two cycles) or the one after (one cycle), PGR 6-21.
fn weighted_size(mf: &MFunc) -> u64 {
    let key = format!("{mf:?}{:?}", (slotfill::enabled(), dagdist::early_on()));
    slptrial::sized(key, || weighted_size_fresh(mf))
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-096
/// [`weighted_size`] computed afresh.
fn weighted_size_fresh(mf: &MFunc) -> u64 {
    let mut ordered = mf.clone();
    // A free DAG1 register holds the loop immediates (crate::cpool), which then pack.
    let _ = cpool::pool(&mut ordered, "cost");
    dagsplit::fold(&mut ordered);
    dagdist::run(&mut ordered);
    // Packing counts: a pooled constant's load packs with a computation, an immediate not.
    peep::pack(&mut ordered);
    slotfill::with_quick(|| slotfill::run(&mut ordered));
    postsched::run(&mut ordered);
    dagdist::run(&mut ordered);
    ordered_cost(&ordered)
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-096, REQ-TC-331, REQ-TC-469
/// The estimate of [`weighted_size`] for a function whose order is final: its instructions
/// weighted by their estimated executions, plus the PM-bus conflicts the instruction cache
/// does not hold, the DAG write-to-use stalls and the DM/PM pairs into one known memory
/// block (slotfill::same_block_pairs).
pub(crate) fn ordered_cost(mf: &MFunc) -> u64 {
    cost_parts(mf).iter().sum()
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-096, REQ-TC-331, REQ-TC-469, REQ-TC-1311
/// The parts of [`ordered_cost`]: weighted instructions (words with [`cost_sim`]), uncached
/// PM-bus accesses, stalls (with [`cost_sim`] also mode writes, branch and compute hazards and
/// taken branches, crate::costsim).
fn cost_parts(mf: &MFunc) -> [u64; 3] {
    let rows = cost_rows(mf);
    let (mut insts, mut pms, mut stalls) = (0u64, 0u64, 0u64);
    for r in &rows {
        insts += r.freq * r.words;
        pms += r.freq * r.pm + r.first;
        stalls += r.freq * (r.dag + r.block + r.result + r.extra) + r.wrap + r.flow;
    }
    if std::env::var_os("SHARC_CC_COST_TRACE").is_some() {
        eprintln!(
            "cost {}: {} = {insts} + PM {pms} + DAG {stalls}",
            mf.name,
            insts + pms + stalls
        );
    }
    [insts, pms, stalls]
}

/// One instruction's terms in [`ordered_cost`]: its estimated executions and the cycles
/// each execution adds beyond its issue cycle, by cause (`wrap`: already weighted).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct CostRow {
    /// The instruction's index in the function.
    pub k: usize,
    /// Its estimated executions (regalloc::frequencies).
    pub freq: u64,
    /// A PM-bus conflict the instruction cache does not hold ([`pm_cached`]).
    pub pm: u64,
    /// The first misses of a PM-bus conflict the cache holds, once per entry of its loop,
    /// weighted (`SHARC_CC_PM_ENTRY` only, [`scope_first_misses`]).
    pub first: u64,
    /// DAG register write-to-use stalls charged to the writer ([`dag_stall`]).
    pub dag: u64,
    /// A DM and a PM access into one memory block (slotfill::same_block_pairs).
    pub block: u64,
    /// Result stalls behind the instructions before it ([`result_stalls`]).
    pub result: u64,
    /// Result stalls across a hardware loop's back edge, weighted ([`loop_wrap_stalls`]).
    pub wrap: u64,
    /// The instruction words it issues (1 unless [`cost_sim`]: then a SIMD toggle's NOP and
    /// the words of a sequence count, crate::costsim).
    pub words: u64,
    /// Cycles beyond issue of a mode write or a status stack operation, and the stall of a
    /// conditional branch behind the compute that sets its condition ([`cost_sim`] only).
    pub extra: u64,
    /// Cycles lost to taken branches, weighted by the estimated taken executions
    /// ([`cost_sim`] only).
    pub flow: u64,
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-096, REQ-TC-331, REQ-TC-469, REQ-TC-1310, REQ-TC-1351, REQ-TC-1370
/// The terms of [`ordered_cost`] per instruction (markers left out), in order.
pub(crate) fn cost_rows(mf: &MFunc) -> Vec<CostRow> {
    let freq = regalloc::estimate_frequencies(mf);
    let scopes = pm_scopes(mf);
    let cached = &scopes.cached;
    let first = if pm_entry() {
        scope_first_misses(mf, &scopes, &freq)
    } else {
        vec![0; mf.insts.len()]
    };
    let same_block = slotfill::same_block_pairs(mf);
    let wrap = loop_wrap_stalls(mf, &freq);
    let idx: Vec<usize> = (0..mf.insts.len())
        .filter(|k| !is_marker(&mf.insts[*k]))
        .collect();
    let sim = cost_sim();
    let flows = if sim {
        costsim::flow_costs(mf, &freq)
    } else {
        Default::default()
    };
    let block_conflict = target::machine().extra(sharc_isa::machine::Extra::DmPmSameBlock) as u64;
    let mut rows = Vec::with_capacity(idx.len());
    for (n, &k) in idx.iter().enumerate() {
        let next = |d: usize| idx.get(n + d).map(|j| &mf.insts[*j]);
        let window: Vec<_> = (1..=dag_window()).map(next).collect();
        rows.push(CostRow {
            k,
            freq: freq[k],
            pm: u64::from(!cached[k] && is_pm_access(&mf.insts[k])),
            first: first[k],
            dag: dag_stall(&mf.insts[k], &window),
            block: same_block[k] as u64 * block_conflict,
            result: row_result_stalls(mf, (&idx, n), sim),
            wrap: wrap.get(&k).copied().unwrap_or(0),
            words: if sim {
                u64::from(emitted_words(&mf.insts[k], &mf.name))
            } else {
                1
            },
            extra: if sim {
                let prev = n.checked_sub(1).map(|p| &mf.insts[idx[p]]);
                costsim::extra(&mf.insts[k], prev)
            } else {
                0
            },
            flow: flows.get(&k).copied().unwrap_or(0),
        });
    }
    rows
}

// TRLC-LINKS: REQ-TC-053
/// [`weighted_size`] of an allocated function after the passes that follow allocation
/// (frame, peepholes, packing): what multifunction packing saves shows only there. A
/// function those passes reject counts as infinitely large.
fn finished_size(mf: &MFunc, used: &std::collections::BTreeSet<mir::Reg>) -> u64 {
    let mut mf = mf.clone();
    let mut used = used.clone();
    let _pool = constant_pool(&mut mf, &mut used);
    match finish_function(&hooks::Active::default(), mf, &used) {
        Ok(done) => weighted_size(&done),
        Err(_) => u64::MAX,
    }
}

// TRLC-LINKS: REQ-TC-501, REQ-TC-1313
/// The result stalls of instruction `idx[n]` ([`result_stalls`]); with `sim` ([`cost_sim`]) at
/// least the multiplier-operand stall of a multifunction instruction before it
/// (crate::costsim::mul_fresh).
fn row_result_stalls(mf: &MFunc, (idx, n): (&[usize], usize), sim: bool) -> u64 {
    let prev = &idx[n.saturating_sub(result_window())..n];
    let m = &mf.insts[idx[n]];
    let r = result_stalls(mf, prev, m);
    if !sim {
        return r;
    }
    let p: Vec<&mir::MI> = prev.iter().map(|k| &mf.insts[*k]).collect();
    r.max(costsim::mul_fresh(&p, m))
}

// TRLC-LINKS: REQ-TC-501, REQ-TC-1313
/// SHARC+ only (with crate::postsched), or any target with [`cost_sim`]: the stall cycles of
/// `m` from computation results of the instructions just before it (`prev`, indices in
/// order; two-cycle results, PRM table 4-36; on the 2146x fresh multiplier operands). The
/// plain 2146x estimate stays as it was.
fn result_stalls(mf: &MFunc, prev: &[usize], m: &mir::MI) -> u64 {
    if !postsched::enabled() && !cost_sim() {
        return 0;
    }
    let at = |(d, k): (usize, &usize)| {
        let x = mi_parts(&mf.insts[*k]).iter();
        let pairs = x.flat_map(|x| mi_parts(m).iter().map(move |y| (x, y)));
        let d = (prev.len() - d) as i32;
        pairs
            .map(|(x, y)| sched::result_stall(mf, (x, y), d))
            .max()
            .unwrap_or(0)
    };
    prev.iter().enumerate().map(at).max().unwrap_or(0) as u64
}

// TRLC-LINKS: REQ-TC-501
/// The instructions (indices, no markers) of the DO loop at `d` ending at label `end`:
/// up to its `LoopEnd`, or, once the loops are finished (peep::finish_loops), up to the
/// instruction after the end label.
fn loop_body(mf: &MFunc, d: usize, end: u32) -> Option<Vec<usize>> {
    let rest = &mf.insts[d + 1..];
    let stop = rest
        .iter()
        .position(|m| *m == mir::MI::LoopEnd(end) || *m == mir::MI::Label(end))?;
    let last = match rest[stop] {
        mir::MI::Label(_) => stop + 1 + rest[stop + 1..].iter().position(|m| !is_marker(m))?,
        _ => stop,
    };
    let body = d + 1..d + 1 + last + usize::from(last != stop);
    Some(body.filter(|k| !is_marker(&mf.insts[*k])).collect())
}

// TRLC-LINKS: REQ-TC-501
/// Weighted extra stall cycles added by a hardware loop's back edge over the linear
/// predecessor stall already charged inside the loop body.
fn wrap_stall_delta(wrap: u64, lin: u64, freq: u64) -> u64 {
    wrap.saturating_sub(lin) * freq
}

// TRLC-LINKS: REQ-TC-501, REQ-TC-1313
/// SHARC+ (with crate::postsched) or [`cost_sim`]: the result stalls of the first instructions of each
/// hardware loop body behind the last ones of the previous pass, weighted by the body's
/// executions ([`result_stalls`] sees only the instructions before the loop there), by
/// instruction.
fn loop_wrap_stalls(mf: &MFunc, freq: &[u64]) -> std::collections::BTreeMap<usize, u64> {
    let mut total = std::collections::BTreeMap::new();
    if !postsched::enabled() && !cost_sim() {
        return total;
    }
    for (d, mi) in mf.insts.iter().enumerate() {
        let mir::MI::Do(_, end) = mi else { continue };
        let Some(body) = loop_body(mf, d, *end) else {
            continue;
        };
        let w = result_window();
        let tail = &body[body.len().saturating_sub(w)..];
        for (j, &k) in body.iter().take(w).enumerate() {
            // the last instructions of the pass before, then the first ones of this pass
            let prev: Vec<usize> = tail.iter().chain(&body[..j]).copied().collect();
            let prev = &prev[prev.len().saturating_sub(w)..];
            let wrap = result_stalls(mf, prev, &mf.insts[k]);
            let lin = result_stalls(mf, &body[..j], &mf.insts[k]);
            *total.entry(k).or_insert(0) += wrap_stall_delta(wrap, lin, freq[k]);
        }
    }
    total
}

// TRLC-LINKS: REQ-TC-052
/// Whether `m` emits no instruction (a label, line or liveness marker).
pub(crate) fn is_marker(m: &mir::MI) -> bool {
    matches!(
        m,
        mir::MI::Label(_) | mir::MI::Loc(..) | mir::MI::Use(_) | mir::MI::Def(_)
    )
}

// TRLC-LINKS: REQ-TC-052
/// The instructions of a machine instruction (the parts of a bundle).
pub(crate) fn mi_parts(m: &mir::MI) -> &[mir::MI] {
    match m {
        mir::MI::Multi(v) => v,
        m => std::slice::from_ref(m),
    }
}

// TRLC-LINKS: REQ-TC-052
/// Whether `m` accesses data over the PM bus.
pub(crate) fn is_pm_access(m: &mir::MI) -> bool {
    mi_parts(m).iter().any(|x| {
        matches!(
            x,
            mir::MI::Ld(_, true, _) | mir::MI::LdIf(_, _, true, _) | mir::MI::St(_, true, _)
        )
    })
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-536
/// The index and modify registers `m` uses to address memory (conditional accesses too) or
/// to MODIFY (by an immediate or a modify register), as crate::sched counts them.
fn addr_uses(m: &mir::MI) -> regs::Regs {
    let mut v = regs::Regs::default();
    for x in mi_parts(m) {
        part_addr_uses(x, &mut v);
    }
    v
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-536
/// Appends the index and modify registers used for addressing by one non-bundle instruction.
fn part_addr_uses(x: &mir::MI, v: &mut regs::Regs) {
    use mir::{Addr, MI};
    match x {
        MI::Ld(_, _, a)
        | MI::LdIf(_, _, _, a)
        | MI::St(_, _, a)
        | MI::LdC(_, _, a)
        | MI::StC(_, _, a) => match a {
            Addr::Off(b, _) | Addr::PostImm(b, _) => v.push(*b),
            Addr::Post(b, m) | Addr::PreM(b, m) => v.extend([*b, *m]),
            Addr::Abs(..) | Addr::Slot(..) => {}
        },
        MI::Modify(_, s, _) => v.push(*s),
        MI::ModifyM(_, s, m) => v.extend([*s, *m]),
        _ => {}
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-095, REQ-TC-547
/// Stall cycles after `m` when it writes an index or modify register that the next
/// instructions `next` (the next first, [`dag_window`] of them) address with: for each such
/// use the target's DAG write-to-use stall at its distance (sharc_isa::machine; 2146x: two cycles for the
/// next, one for the one after; SHARC+: four down to one, none after an immediate).
pub(crate) fn dag_stall(m: &mir::MI, next: &[Option<&mir::MI>]) -> u64 {
    // Every use within the window stalls, as the simulator counts it (not only the first).
    let at = |(d, x): (usize, Option<&mir::MI>)| x.map_or(0, |x| dag_stall_at(m, x, d + 1));
    next.iter().copied().enumerate().map(at).sum()
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-095
/// How many instructions after a DAG register write its use may stall (2146x 2, SHARC+ 4).
pub(crate) fn dag_window() -> usize {
    let m = target::machine();
    (1..8)
        .take_while(|&d| m.stall(sharc_isa::machine::Hazard::DagLoadToAddr, d) > 0)
        .count()
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-095
/// How many instructions after a computation a reader of its result may stall (two-cycle
/// results, fresh multiplier operands, 64-bit forwarding; sharc_isa::machine): 2146x 1,
/// SHARC+ 2.
pub(crate) fn result_window() -> usize {
    use sharc_isa::machine::Hazard;
    let m = target::machine();
    let hazards = [
        Hazard::TwoCycleResult,
        Hazard::MulOperandsFresh,
        Hazard::Dp64Forward,
    ];
    let stalls = |d: u32| hazards.iter().any(|h| m.stall(*h, d) > 0);
    (1..8).take_while(|&d| stalls(d)).count()
}

// TRLC-LINKS: REQ-TC-052
/// Whether `x` addresses with an index or modify register `m` loads ([`dag_loads`]).
fn dag_hit(m: &mir::MI, x: &mir::MI) -> bool {
    if matches!(m, mir::MI::Call(_) | mir::MI::CallInd(_)) {
        return false;
    }
    let uses = addr_uses(x);
    if uses.is_empty() {
        return false;
    }
    let mut defs = mi_parts(m).iter().flat_map(dag_loads);
    defs.any(|r| uses.contains(&r))
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-466
/// The index and modify registers one instruction `p` (no bundle) loads: every write of
/// one but an access's post-modify update, which stalls nothing (PGR 4-111; sharc-wcet
/// `pipe::dag_loads`, crate::sched).
fn dag_loads(p: &mir::MI) -> regs::Regs {
    use mir::{Addr, MI};
    if call_linkage_end(p) {
        return [mir::Reg::I(6), mir::Reg::I(7)].into_iter().collect();
    }
    let update = match p {
        MI::Ld(_, _, a) | MI::St(_, _, a) | MI::LdC(_, _, a) | MI::StC(_, _, a) => match a {
            Addr::Post(i, _) | Addr::PostImm(i, _) => Some(*i),
            _ => None,
        },
        _ => None,
    };
    let loaded = match p {
        MI::Ld(d, ..) | MI::LdC(d, ..) => Some(*d),
        _ => None,
    };
    // A B or L register write stalls the accesses through the I register of its number
    // like an I write (PGR 4-111; the simulator and sharc-wcet count it so).
    let as_index = |r: mir::Reg| match r {
        mir::Reg::Sys(mir::Sys::B(n) | mir::Sys::L(n)) => mir::Reg::I(n),
        r => r,
    };
    p.defs_uses()
        .0
        .into_iter()
        .map(as_index)
        .filter(|r| matches!(r, mir::Reg::I(_) | mir::Reg::M(_)))
        .filter(|r| Some(*r) != update || Some(*r) == loaded)
        .collect()
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-095
/// Whether `p` is the last instruction of a call's linkage, the return address push
/// `DM(I7, M7) = PC` in its second delay slot (docs/abi.md). The instruction after it runs
/// right after the callee's return, whose last delay slot is `RFRAME` (I7 = I6, I6 =
/// DM(0, I6)): for DAG stalls it stands for that RFRAME, which loads I6 and I7 one
/// instruction before (an access through either there stalls, as the simulator counts it).
fn call_linkage_end(p: &mir::MI) -> bool {
    use mir::{Addr, Reg, Sys, MI};
    matches!(
        p,
        MI::St(Reg::Sys(Sys::Pc), false, Addr::Post(Reg::I(7), Reg::M(7)))
    )
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-095
/// The stall of `x`, `d` instructions after `m`, from a DAG register `m` writes (an
/// immediate load: [`sharc_isa::machine::Hazard::DagImmToAddr`]).
pub(crate) fn dag_stall_at(m: &mir::MI, x: &mir::MI, d: usize) -> u64 {
    use sharc_isa::machine::Hazard;
    if !dag_hit(m, x) {
        return 0;
    }
    let imm = mi_parts(m).iter().all(|p| matches!(p, mir::MI::Li(..)));
    let h = if imm {
        Hazard::DagImmToAddr
    } else {
        Hazard::DagLoadToAddr
    };
    target::machine().stall(h, d as u32) as u64
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-096
/// Per instruction: whether the instruction cache absorbs a PM-bus conflict there. A PM-bus
/// data access conflicts with the fetch of a later instruction, which the cache then keeps;
/// distance and geometry come from the target's model (sharc_isa::machine `pm_conflict`;
/// ADSP-2146x, PGR 4-80: the instruction two after it, 16 sets by address bits 3-0, two
/// entries each, least recently used replaced). In a loop that calls nothing, a set with at most two such instructions holds
/// them after the first iteration, and one with more misses every time (cyclic order,
/// LRU); addresses are estimated by instruction positions in the loop. In a loop that calls
/// (whose callees use the cache too) only at most 32 such instructions in all count as
/// cached. An instruction counts by its innermost loop.
pub(crate) fn pm_cached(mf: &MFunc) -> Vec<bool> {
    pm_scopes(mf).cached
}

/// Per instruction the verdict of [`pm_cached`] and, for a cached PM-bus access, the loop it
/// stays cached in ([`pm_scopes`]).
struct PmScopes {
    /// The verdict of [`pm_cached`].
    cached: Vec<bool>,
    /// The outermost loop (an index into `loops`) whose every loop from the access's innermost
    /// one out holds it: its conflict misses once per entry of that loop.
    scope: Vec<Option<usize>>,
    /// The function's control-flow graph.
    g: regalloc::Cfg,
    /// Its natural loops.
    loops: Vec<(usize, std::collections::BTreeSet<usize>)>,
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-096, REQ-TC-1370
/// [`pm_cached`] and the persistence scope of each cached PM-bus access (Ferdinand and
/// Wilhelm's persistence analysis by loop level): its loops are taken from the inside out
/// while the cache holds it in each.
fn pm_scopes(mf: &MFunc) -> PmScopes {
    let g = regalloc::cfg(mf);
    let mut st = ScopeWalk::new(mf.insts.len());
    let mut loops = regalloc::natural_loops(&g);
    // Outer loops first; visited from the last, so the innermost verdict comes first.
    loops.sort_by_key(|(_, b)| std::cmp::Reverse(b.len()));
    let mut fetches = std::collections::BTreeMap::new();
    let scoped = pm_entry();
    let at = word_offsets(mf);
    for (l, (_, blocks)) in loops.iter().enumerate().rev() {
        let mut range: Vec<usize> = blocks
            .iter()
            .flat_map(|b| g.blocks[*b].0..g.blocks[*b].1)
            .collect();
        range.sort_unstable();
        let found = loop_pm_fetches(mf, &range, &at);
        let verdicts = pm_verdicts(&found);
        let held = if scoped {
            loop_pm_scoped(&found, &mut fetches)
        } else {
            verdicts.clone()
        };
        for ((k, hit), (_, keeps)) in verdicts.into_iter().zip(held) {
            st.note(k, l, (hit, keeps));
        }
    }
    PmScopes {
        cached: st.cached,
        scope: st.scope,
        g,
        loops,
    }
}

/// The walk of [`pm_scopes`] over the loops from the inside out.
struct ScopeWalk {
    cached: Vec<bool>,
    scope: Vec<Option<usize>>,
    seen: Vec<bool>,
    open: Vec<bool>,
}

impl ScopeWalk {
    // TRLC-LINKS: REQ-TC-1370
    /// Nothing seen yet, for a function of `n` instructions.
    fn new(n: usize) -> ScopeWalk {
        ScopeWalk {
            cached: vec![false; n],
            scope: vec![None; n],
            seen: vec![false; n],
            open: vec![false; n],
        }
    }

    // TRLC-LINKS: REQ-TC-1370
    /// Access `k` in loop `l`: the cache holds it there (`hit`, the innermost loop's is the
    /// verdict) and keeps it with the fetches of the loops inside (`keeps`); the scope grows
    /// while every loop so far keeps it.
    fn note(&mut self, k: usize, l: usize, (hit, keeps): (bool, bool)) {
        if !self.seen[k] {
            self.seen[k] = true;
            self.cached[k] = hit;
            self.open[k] = hit;
        }
        self.open[k] &= keeps;
        if self.open[k] {
            self.scope[k] = Some(l);
        }
    }
}

// TRLC-LINKS: REQ-TC-1370
/// Whether a PM-bus conflict the instruction cache holds in a loop still counts its first
/// miss on each entry of that loop (`SHARC_CC_PM_ENTRY=1`, [`scope_first_misses`]).
pub(crate) fn pm_entry() -> bool {
    sir::clock::settings::switch_on("SHARC_CC_PM_ENTRY")
}

// TRLC-LINKS: REQ-TC-1370
/// [`scope_first_misses`] of `mf` (tests).
#[cfg(test)]
fn pm_first_misses(mf: &MFunc, freq: &[u64]) -> Vec<u64> {
    scope_first_misses(mf, &pm_scopes(mf), freq)
}

// TRLC-LINKS: REQ-TC-1370
/// Per instruction, weighted: the misses of a PM-bus conflict that [`pm_cached`] holds, one
/// per entry of the outermost loop it stays cached in (`p`: [`pm_scopes`] of `mf`; `freq`:
/// [`regalloc::estimate_frequencies`]; entries: regalloc::loop_entries). A short inner loop
/// whose sets the code around it loads again misses on every entry; counted as never
/// missing, a three-pass loop's conflicts were a third of their cost.
fn scope_first_misses(mf: &MFunc, p: &PmScopes, freq: &[u64]) -> Vec<u64> {
    let entries = regalloc::loop_entries(mf, (&p.g, &p.loops), freq);
    (0..mf.insts.len())
        .map(|k| match p.scope[k] {
            Some(l) if p.cached[k] && is_pm_access(&mf.insts[k]) => entries[l],
            _ => 0,
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-096, REQ-TC-330, REQ-TC-1315
/// The PM-bus accesses of a loop (with their fetches, [`loop_pm_fetches`]) and whether
/// the instruction cache holds their conflicts ([`pm_cached`]); with [`cost_sim`], on a target
/// whose conflicting fetch follows the loop back, near the end of a contiguous loop it is at
/// the loop's top (crate::costsim::fetch_after).
fn pm_verdicts((calls, pm): &(bool, Vec<(usize, u32)>)) -> Vec<(usize, bool)> {
    let calls = *calls;
    use sharc_isa::icache;
    let c = target::machine().pm_conflict();
    let fills: Vec<u32> = pm.iter().map(|p| p.1).collect();
    let load = icache::SetLoad::of(c, &fills);
    let hit = |a: u32| {
        if calls {
            pm.len() <= icache::capacity(c)
        } else {
            load.keeps(a)
        }
    };
    pm.iter().map(|(k, a)| (*k, hit(*a))).collect()
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-096, REQ-TC-330, REQ-TC-1315, REQ-TC-1370
/// Whether the loop made of the instructions `range` (in order) calls, and its PM-bus
/// accesses with the word offset of the fetch each conflicts with there
/// ([`pm_verdicts`]).
fn loop_pm_fetches(mf: &MFunc, range: &[usize], at: &[u32]) -> (bool, Vec<(usize, u32)>) {
    let calls = range
        .iter()
        .any(|k| matches!(mf.insts[*k], mir::MI::Call(_) | mir::MI::CallInd(_)));
    // (instruction, cache set of the instruction two after it), by word offset in the
    // function: the sets of two instructions collide when their offsets do, whatever the
    // function's address.
    use sharc_isa::icache;
    let c = target::machine().pm_conflict();
    let cyclic = (cost_sim() && c.follows_loop)
        .then(|| costsim::loop_words(mf, range, at))
        .flatten();
    let fetch = |k: usize| match &cyclic {
        Some(words) => costsim::fetch_after(words, at[k], c.distance),
        None => icache::conflict_fetch(c, at[k]),
    };
    let pm = range
        .iter()
        .copied()
        .filter(|k| is_pm_access(&mf.insts[*k]))
        .map(|k| (k, fetch(k)))
        .collect();
    (calls, pm)
}

// TRLC-LINKS: REQ-TC-1370
/// The verdicts of a loop (its accesses and fetches, [`loop_pm_fetches`]) for the persistence
/// scope ([`pm_scopes`]): each access with every fetch it conflicts with in this loop and in
/// the loops inside it (`fetches`, added to). Where the conflicting fetch follows the executed path (SHARC+), an access near
/// an inner loop's end fetches the inner loop's top on its passes and the code after the
/// loop on its last one: both load the cache, so the enclosing loop counts both.
fn loop_pm_scoped(
    (calls, pm): &(bool, Vec<(usize, u32)>),
    fetches: &mut std::collections::BTreeMap<usize, std::collections::BTreeSet<u32>>,
) -> Vec<(usize, bool)> {
    use sharc_isa::icache;
    let c = target::machine().pm_conflict();
    let calls = *calls;
    for (k, a) in pm {
        fetches.entry(*k).or_default().insert(*a);
    }
    let fills: Vec<u32> = pm
        .iter()
        .flat_map(|(k, _)| fetches[k].iter().copied())
        .collect::<std::collections::BTreeSet<u32>>()
        .into_iter()
        .collect();
    let load = icache::SetLoad::of(c, &fills);
    let hit = |k: usize| {
        if calls {
            pm.len() <= icache::capacity(c)
        } else {
            fetches[&k].iter().all(|a| load.keeps(*a))
        }
    };
    pm.iter().map(|(k, _)| (*k, hit(*k))).collect()
}

// TRLC-LINKS: REQ-TC-330, REQ-TC-335
/// The word offset of each instruction in the function as emitted: a marker takes none, a
/// call or return sequence the words of its expansion (one per instruction of its text).
pub(crate) fn word_offsets(mf: &MFunc) -> Vec<u32> {
    let mut at = Vec::with_capacity(mf.insts.len());
    let mut w = 0u32;
    for m in &mf.insts {
        at.push(w);
        w += emitted_words(m, &mf.name);
    }
    at
}

// TRLC-LINKS: REQ-TC-330, REQ-TC-335, REQ-TC-1312
/// The instruction words `m` emits (with [`cost_sim`]: each statement of its text).
fn emitted_words(m: &mir::MI, func: &str) -> u32 {
    if is_marker(m) || matches!(m, mir::MI::LoopEnd(_)) {
        return 0;
    }
    let words = || {
        let text = m.asm(func);
        if cost_sim() {
            return costsim::words(&text);
        }
        (text.matches(';').count() as u32).max(1)
    };
    if m.one_statement() {
        debug_assert_eq!(words(), 1, "{m:?}");
        return 1;
    }
    words()
}

// TRLC-LINKS: REQ-TC-1311, REQ-TC-1335
/// Whether the cost model counts what the simulator charges and the plain model leaves out
/// (`SHARC_CC_COST_SIM`, on by default, REQ-TC-1335; crate::costsim).
pub(crate) fn cost_sim() -> bool {
    costsim::forced() || sir::clock::settings::switch_on("SHARC_CC_COST_SIM")
}

// TRLC-LINKS: REQ-TC-053
/// The loop immediates of an allocated function moved to a constant pool (crate::cpool):
/// the pool's global, its base register added to the registers the frame saves.
fn constant_pool(
    mf: &mut MFunc,
    used: &mut std::collections::BTreeSet<mir::Reg>,
) -> Option<sir::Global> {
    let sym = format!("{}.cpool", mf.name);
    let p = cpool::pool(mf, &sym)?;
    used.insert(p.base);
    Some(sir::Global {
        name: sym,
        space: Space::Dm,
        words: p.words.len() as u32,
        align: 1,
        wide: false,
        init: Some(p.words.into_iter().map(InitWord::Word).collect()),
        readonly: true,
        export: false,
        section: None,
        facts: Default::default(),
    })
}

// TRLC-LINKS: REQ-TC-462
/// The global of a constant stream's table (crate::cstream), in `.pmdata` or a DM data
/// section.
fn stream_table(t: cstream::Table) -> sir::Global {
    sir::Global {
        name: t.sym,
        space: if t.pm { Space::Pm } else { Space::Dm },
        words: t.words.len() as u32,
        align: 1,
        wide: false,
        init: Some(t.words.into_iter().map(InitWord::Word).collect()),
        readonly: true,
        export: false,
        section: None,
        facts: Default::default(),
    }
}

/// Most instructions a software-pipelined loop may add (prologue, epilogue, fallback and
/// checks) in an `opt_size` function.
pub const SIZE_PIPELINE_GROWTH: usize = 4;

// TRLC-LINKS: REQ-TC-218
/// Instructions of the body of the DO loop ending at `l` (a bundle is one), and the
/// scaled estimated executions of its body per function entry (`regalloc::frequencies_scaled`).
fn do_body(mf: &MFunc, l: u32) -> Option<(usize, u64)> {
    let s = mf
        .insts
        .iter()
        .position(|m| matches!(m, mir::MI::Do(_, x) if *x == l))?;
    let e = mf
        .insts
        .iter()
        .position(|m| matches!(m, mir::MI::LoopEnd(x) if *x == l))?;
    let body: Vec<&mir::MI> = mf.insts[s + 1..e]
        .iter()
        .filter(|m| {
            !matches!(
                m,
                mir::MI::Label(_) | mir::MI::Loc(..) | mir::MI::Use(_) | mir::MI::Def(_)
            )
        })
        .collect();
    let n = body.len() + body_result_stalls(mf, &body);
    let freq = regalloc::frequencies_scaled(mf)
        .get(s + 1)
        .copied()
        .unwrap_or(1);
    Some((n, freq))
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-095, REQ-TC-218
/// On SHARC+, the stall cycles of a loop body from computation results read too early
/// (two-cycle results, PRM table 4-36), across the loop back edge too: a pipelined loop
/// saves those stalls as well as instructions (`dk_osc`: a 19-instruction body ran 32
/// cycles a pass). None on the ADSP-2146x, whose bodies keep their instruction count.
fn body_result_stalls(mf: &MFunc, body: &[&mir::MI]) -> usize {
    if !target::cpu().has_dp() || body.is_empty() {
        return 0;
    }
    let parts = |m: &'_ mir::MI| -> Vec<mir::MI> {
        match m {
            mir::MI::Multi(v) => v.clone(),
            o => vec![o.clone()],
        }
    };
    let n = body.len();
    let stall = |x: &mir::MI, y: &mir::MI, d: i32| -> i32 {
        let (px, py) = (parts(x), parts(y));
        px.iter()
            .flat_map(|a| py.iter().map(move |b| (a, b)))
            .map(|(a, b)| sched::result_stall(mf, (a, b), d))
            .max()
            .unwrap_or(0)
    };
    (0..n)
        .map(|j| {
            (1..=result_window().min(n))
                .map(|d| stall(body[(j + n - d) % n], body[j], d as i32))
                .max()
                .unwrap_or(0)
                .max(0) as usize
        })
        .sum()
}

// TRLC-LINKS: REQ-TC-218
/// Pre-allocation body lengths for every `DO` loop in `mf`.
fn do_body_lens(mf: &MFunc) -> std::collections::BTreeMap<u32, usize> {
    mf.insts
        .iter()
        .filter_map(|m| match m {
            mir::MI::Do(_, l) => do_body(mf, *l).map(|(n, _)| (*l, n)),
            _ => None,
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-054, REQ-TC-385
/// Software pipelining and register allocation: the SIMD trials
/// ([`slptrial::simd_trials`]), then the pipelining trials on top ([`pipeline_trials`]).
fn pipeline_and_allocate(
    base: &MFunc,
    attrs: &sir::FuncAttrs,
) -> Result<(MFunc, std::collections::BTreeSet<mir::Reg>), Unsupported> {
    let mut got = match pipeline_and_allocate_once(base, attrs) {
        Ok(g) if g.0.pair40.is_empty() => return Ok(g),
        Ok(g) => Some(g),
        // A paired form the later passes cannot take: the function without.
        Err(_) if has_pair40_candidate(base) => None,
        Err(e) => return Err(e),
    };
    // A paired loop of 40-bit values is kept by the kernel it got, against the kernel the
    // same loop gets unpaired: a form that came out no shorter per iteration is refused for
    // that loop and the function compiled again.
    let mut plain = base.clone();
    plain.pair40_off = true;
    let plain = pipeline_and_allocate_once(&plain, attrs)?;
    let mut trial = base.clone();
    while let Some(g) = &got {
        let slow = pair40_slower(&g.0, &plain.0);
        if slow.is_empty() {
            break;
        }
        for (l, form) in slow {
            *trial.no_pair40.entry(l).or_default() |= form;
        }
        got = pipeline_and_allocate_once(&trial, attrs).ok();
    }
    Ok(got.filter(|g| !g.0.pair40.is_empty()).unwrap_or(plain))
}

// TRLC-LINKS: REQ-TC-1591
/// Whether `mf` has a DO loop that moves a 40-bit value (a candidate of crate::simd's
/// pairing of 40-bit loops).
fn has_pair40_candidate(mf: &MFunc) -> bool {
    !mf.wide.is_empty() && mf.insts.iter().any(|m| matches!(m, mir::MI::Do(..)))
}

// TRLC-LINKS: REQ-TC-1591
/// The paired loops of 40-bit values of the allocated function `mf` ([`MFunc::pair40`], with
/// their forms) whose kernel (two iterations a pass, with its result stalls and with the
/// bundles split that its registers do not fit) is no shorter
/// than twice the kernel of the same loop in `plain`, the function compiled without pairing
/// (the planned kernel where that loop cannot be measured). A paired loop that cannot be
/// measured counts as no shorter.
fn pair40_slower(mf: &MFunc, plain: &MFunc) -> Vec<(u32, u8)> {
    // The bundles the registers do not fit are split, as in the finished function: a body is
    // counted in the instructions it will have.
    let split = |f: &MFunc| {
        let mut f = f.clone();
        bundle::finalize(&mut f);
        f
    };
    let (mf, plain) = (&split(mf), &split(plain));
    let slower = |(l, (bound, form)): (&u32, &(i32, u8))| {
        // (lane pairing keeps one iteration a pass: its bound is the plain kernel itself)
        let per = if *form == slp::LANES40 { 1 } else { 2 };
        if per == 1 && slp::lanes40_always() {
            return false;
        }
        let twice = do_body(plain, *l).map_or(i64::from(*bound), |(n, _)| per * n as i64);
        let got = do_body(mf, *l).map(|x| x.0);
        if std::env::var_os("SHARC_CC_DUMP").is_some() {
            eprintln!(
                "{}: 40-bit loop {l}: kernel {got:?} for {per} of the plain {twice}",
                mf.name
            );
        }
        got.is_none_or(|n| n as i64 >= twice)
    };
    let slow = mf.pair40.iter().filter(|x| slower(*x));
    slow.map(|(l, (_, form))| (*l, *form)).collect()
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-054, REQ-TC-385
/// [`pipeline_and_allocate`] of `base` as it is.
fn pipeline_and_allocate_once(
    base: &MFunc,
    attrs: &sir::FuncAttrs,
) -> Result<(MFunc, std::collections::BTreeSet<mir::Reg>), Unsupported> {
    // SIMD loops first (each kept if allocation needs no more spills and puts no stack
    // access into the SIMD region), then pipelining on top. A trial whose allocation fails
    // (a SIMD region that keeps needing reloads never converges) is rejected, not an error
    // of the function: the code without that loop's SIMD form is allocated instead.
    let nosimd = !attrs.simd() || std::env::var_os("SHARC_CC_NOSIMD").is_some();
    let nopipe = attrs.no_pipeline || std::env::var_os("SHARC_CC_NOPIPE").is_some();
    let mut got = pipeline_trials(&slptrial::simd_trials(base, nosimd), attrs.opt_size, nopipe)?;
    if !simd::regions_clean(&got.0) {
        // The final allocation runs passes the SIMD trials' probe does not (the SHARC+
        // list schedule, multiplier/ALU pairs) and put stack accesses into a region: the
        // trials again, judged on that allocation ([`slptrial::with_final_probe`]).
        let vbase = slptrial::with_final_probe(|| slptrial::simd_trials(base, nosimd));
        got = pipeline_trials(&vbase, attrs.opt_size, nopipe)?;
    }
    if !simd::regions_clean(&got.0) {
        got = pipeline_trials(&slptrial::simd_trials(base, true), attrs.opt_size, nopipe)?;
    }
    // Spill slots accessed in SIMD mode move to the pair-spill area (crate::pairspill).
    if !pairspill::lower(&mut got.0, &mut got.1) {
        got = pipeline_trials(&slptrial::simd_trials(base, true), attrs.opt_size, nopipe)?;
    }
    if let Some(e) = got.0.ra_check_failed.take() {
        return Err(Unsupported(e));
    }
    Ok(got)
}

/// An allocated pipelining trial: the function, its registers, spill slots added and the
/// spill cost (regalloc::spill_cost).
pub(crate) type PipeAlloc = (MFunc, std::collections::BTreeSet<mir::Reg>, usize, u64);

// TRLC-LINKS: REQ-TC-053
/// The function with the loops `keep` accepts pipelined, allocated.
pub(crate) fn pipe_alloc(
    base: &MFunc,
    keep: &dyn Fn(u32) -> bool,
) -> Result<PipeAlloc, Unsupported> {
    pipe_alloc_with_pre(base, keep).map(|(r, _)| r)
}

// TRLC-LINKS: REQ-TC-053
/// SIMD and pipelining have finished adjusting the trip count. Use the
/// sequencer's 16-bit immediate instead of allocating a register for it.
/// Leave nested loops to the allocator and outer-loop SIMD hoister: changing
/// their live ranges can cost more callee saves than the loads we remove.
/// Returns whether any loop changed.
fn fold_trip_counts(mf: &mut MFunc) -> bool {
    use mir::{Imm, Reg, MI};
    let mut folded = false;
    for k in lone_loops(&mf.insts) {
        match &mut mf.insts[k - 1..=k] {
            [MI::Li(r, Imm::Num(n @ 1..=65535)), MI::Do(c, _)] if r == c && r.is_virtual() => {
                *c = Reg::LoopImm(*n as u16);
                folded = true;
            }
            _ => {}
        }
    }
    folded
}

// TRLC-LINKS: REQ-TC-053
/// The `DO`s after the first instruction of the loops neither inside another nor around one.
fn lone_loops(insts: &[mir::MI]) -> Vec<usize> {
    let mut depth = 0;
    let mut nested = false;
    let mut lone = Vec::new();
    for (k, mi) in insts.iter().enumerate().skip(1).rev() {
        match mi {
            mir::MI::LoopEnd(_) => {
                nested = depth > 0;
                depth += 1;
            }
            mir::MI::Do(..) => {
                depth -= 1;
                lone.extend((depth == 0 && !nested).then_some(k));
            }
            _ => {}
        }
    }
    lone
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-218
/// [`pipe_alloc`] together with the pre-allocation `DO` loop body lengths (so `loop_gain`
/// measures what the shorter loop saves without double-counting in-loop spills).
fn pipe_alloc_with_pre(
    base: &MFunc,
    keep: &dyn Fn(u32) -> bool,
) -> Result<(PipeAlloc, std::collections::BTreeMap<u32, usize>), Unsupported> {
    let mut piped = base.clone();
    sched::pipeline(&mut piped, keep);
    let folded = fold_trip_counts(&mut piped);
    // (Not at -Os: what the pipeliner left helps the allocation there: fir128.c has 53
    // stack accesses then and not 85.)
    if folded || (target::five_stage() && !piped.opt_size) {
        peep::dce(&mut piped);
    }
    // Multiplier/ALU pairs whose groups the allocation cannot serve are left out and the
    // function allocated again (crate::mfpair::feedback).
    let mut round = 0;
    loop {
        let mut mf = piped.clone();
        mfpair::run(&mut mf);
        let pre_lens = do_body_lens(&mf);
        let pre = mfpair::pairing_on().then(|| mf.clone());
        let got = alloc_piped(mf)?;
        match pre {
            Some(pre) if round < MF_ROUNDS && mfpair::feedback(&pre, &got.0) > 0 => round += 1,
            _ => return Ok((got, pre_lens)),
        }
    }
}

/// How often a function is allocated again without the multiplier/ALU pairs the previous
/// allocation split.
const MF_ROUNDS: usize = 2;

// TRLC-LINKS: REQ-TC-341
/// Whether estimate `new` is at least [`MF_MARGIN_PERMILLE`] per mille below `old`: the
/// estimate weighs every block of a loop alike, and pair schedules estimated within a few
/// units of program order measured slower (shaper_os2 +0.6 %, trk +6 %).
fn clearly_faster(new: u64, old: u64) -> bool {
    u128::from(new) * 1000 <= u128::from(old) * u128::from(1000 - MF_MARGIN_PERMILLE)
}

/// The estimated gain a pair schedule needs, per mille.
const MF_MARGIN_PERMILLE: u64 = 5;

// TRLC-LINKS: REQ-TC-053
/// Allocation of a scheduled function (the end of [`pipe_alloc`]).
fn alloc_piped(mf: MFunc) -> Result<PipeAlloc, Unsupported> {
    slptrial::piped(mf, alloc_piped_fresh)
}

// TRLC-LINKS: REQ-TC-053
/// [`alloc_piped`] made afresh.
fn alloc_piped_fresh(mut mf: MFunc) -> Result<PipeAlloc, Unsupported> {
    if bundle::pair_prefs_on() {
        bundle::straight_prefs(&mut mf);
    }
    // Rematerialised values count as spills (regalloc::remats).
    let slots = mf.slots.len() + regalloc::remats();
    let cost0 = regalloc::spill_cost();
    let mut used = regalloc::allocate_dp(&mut mf)?;
    let cost = regalloc::spill_cost() - cost0;
    regalloc::expand_mr_copies(&mut mf);
    mir::expand_circ(&mut mf);
    regalloc::flip_spaces(&mut mf);
    if regalloc::m_rotation_enabled() {
        regalloc::rotate_fixed_m(&mut mf, &mut used);
    }
    let spills = mf.slots.len() + regalloc::remats() - slots;
    Ok((mf, used, spills, cost))
}

/// The best allocation so far of the pipelining trials and what a new one is judged against.
struct Best {
    mf: MFunc,
    used: std::collections::BTreeSet<mir::Reg>,
    cost: u64,
    pre_lens: std::collections::BTreeMap<u32, usize>,
    plain_spills: usize,
    size: bool,
}

/// A kept trial: function, registers, spill cost, pre-allocation loop lengths and its score.
type Kept = (
    MFunc,
    std::collections::BTreeSet<mir::Reg>,
    u64,
    std::collections::BTreeMap<u32, usize>,
    i64,
);

// ENGMODEL-LINKS: TR-CCF-PIPELINE-KEPT, EVT-SM-CCF-PIPELINE-KEPT
// TRLC-LINKS: REQ-TC-053, REQ-TC-218
/// Pipelining and register allocation of the function after its SIMD trials. Pipelined
/// loops raise register pressure, so each loop is kept pipelined only if allocation then
/// needs no more spill slots than without it, or if the spill code it adds costs less than
/// half of what the shorter loop saves (each instruction weighted 10^(loop depth),
/// `regalloc::spill_cost`). For size: a pipelined loop only if it adds at most
/// [`SIZE_PIPELINE_GROWTH`] instructions.
fn pipeline_trials(
    base: &MFunc,
    size: bool,
    nopipe: bool,
) -> Result<(MFunc, std::collections::BTreeSet<mir::Reg>), Unsupported> {
    let ((plain, plain_used, plain_spills, plain_cost), plain_pre) =
        pipe_alloc_with_pre(base, &|_| false)?;
    let mut best = Best {
        mf: plain,
        used: plain_used,
        cost: plain_cost,
        pre_lens: plain_pre,
        plain_spills,
        size,
    };
    let cands = if nopipe {
        Vec::new()
    } else {
        sched::pipeline(&mut base.clone(), &|_| true)
    };
    let mut accepted: Vec<u32> = Vec::new();
    for l in seed_rotate(cands) {
        let mut trial = accepted.clone();
        trial.push(l);
        if let Some((mf, used, cost, pre_lens, _)) = pipe_trial(base, &trial, &best) {
            accepted = trial;
            best = Best {
                mf,
                used,
                cost,
                pre_lens,
                ..best
            };
        }
    }
    sched::clear_variants();
    Ok((best.mf, best.used))
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-696
/// The pipelining trial `trial` (its last loop new) if it is kept ([`variant_trial`]). A plan
/// that took bases into different globals as independent is also tried with them tested
/// (sched::set_tested), keeping the one whose saving net of spill code is larger (the freer
/// schedule lowers the II but may need more registers).
fn pipe_trial(base: &MFunc, trial: &[u32], best: &Best) -> Option<Kept> {
    let l = *trial.last()?;
    let got = variant_trial(base, trial, best);
    if !sched::took_apart(l) {
        return got;
    }
    let got = got.filter(|k| apart_pays(k, best));
    let plain = sched::is_plain(l);
    sched::set_plain(l, false);
    sched::set_tested(l, true);
    let tested = variant_trial(base, trial, best);
    if kept_score(&tested) > kept_score(&got) {
        return tested;
    }
    sched::set_tested(l, false);
    sched::set_plain(l, plain);
    got
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-696
/// Whether a kept trial whose plan took bases into different globals as independent is worth
/// it against `best`: it adds no spill cost, or it is estimated cheaper as it will be packed
/// ([`best_size`]). Its saving is counted before spill insertion and packing: `comp_db_fast`'s
/// loop, pipelined that way with 80 spill slots against 47, was one instruction shorter
/// allocated, 1.3 % dearer estimated packed and 4.7 % slower measured. Without added spill
/// cost the packed estimate is not asked: it rated `node_mix`'s loops 0.3 % dearer, and they
/// run 3.3 % faster.
fn apart_pays(kept: &Kept, best: &Best) -> bool {
    kept.2 <= best.cost || best_size(&kept.0) < best_size(&best.mf)
}

// TRLC-LINKS: REQ-TC-053
/// What a kept trial saves net of its spill code (`i64::MIN`: not kept).
fn kept_score(g: &Option<Kept>) -> i64 {
    g.as_ref().map_or(i64::MIN, |x| x.4)
}

// TRLC-LINKS: REQ-TC-053
/// The pipelining trial `trial` (its last loop new) if it is kept. A rewritten body
/// (sched: coalesced copies, twin pointer) or a SIMD loop of several stages is also tried
/// as it is (a SIMD loop in one stage), keeping the one whose saving net of spill code is
/// larger (the rewrite lowers the II but may need more registers).
fn variant_trial(base: &MFunc, trial: &[u32], best: &Best) -> Option<Kept> {
    let l = *trial.last()?;
    let got = judge_pipelined(base, trial, best);
    // Paired and scalar bodies use different trip counts and drains. Only
    // retry the scalar pipeline when allocation rejects the paired one.
    if !sched::varied(l) || (sched::paired(l) && got.is_some()) {
        return got;
    }
    sched::set_plain(l, true);
    let plain = judge_pipelined(base, trial, best);
    if kept_score(&plain) >= kept_score(&got) {
        return plain;
    }
    sched::set_plain(l, false);
    got
}

// TRLC-LINKS: REQ-TC-053
/// What loop `l` saves per pass in `new` against `old` before spill insertion, weighted by
/// its scaled execution frequency.
fn loop_gain(
    (old_pre, new_pre): (
        &std::collections::BTreeMap<u32, usize>,
        &std::collections::BTreeMap<u32, usize>,
    ),
    new: &MFunc,
    l: u32,
) -> u64 {
    match (old_pre.get(&l), new_pre.get(&l), do_body(new, l)) {
        // The new body consumes two inputs. Compare against two passes
        // of the old loop, weighted by the new body's execution count.
        (Some(&a), Some(&b), Some((_, w))) if sched::paired(l) => {
            (2 * a).saturating_sub(b) as u64 * w
        }
        (Some(&a), Some(&b), Some((_, w))) if a > b => (a - b) as u64 * w,
        _ => 0,
    }
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-218
/// Default spill-cost rule: added spill code costs strictly less than half the loop's
/// cycle saving (`2 * extra < gain`, exact in `u128`).
fn spills_pay_default(extra: u64, gain: u64) -> bool {
    u128::from(extra) * 2 < u128::from(gain)
}

// TRLC-LINKS: REQ-TC-053
/// Whether `extra` spill cost is worth a `gain` (less than half of it;
/// SHARC_CC_PIPE_SPILL_COST=0: never; SHARC_CC_PIPE_FORCE: always).
fn spills_pay(extra: u64, gain: u64) -> bool {
    let off = std::env::var_os("SHARC_CC_PIPE_SPILL_COST").is_some_and(|v| v == "0");
    std::env::var_os("SHARC_CC_PIPE_FORCE").is_some() || (!off && spills_pay_default(extra, gain))
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-218
/// Pure acceptance predicate of [`judge_pipelined`]: keeps a pipelined trial iff it adds no
/// spill slots or `spills_ok` accepts its added spill cost, respects `-Os` growth, and
/// leaves every SIMD region clean.
fn accept_pipelined(
    (spills, plain_spills): (usize, usize),
    spills_ok: bool,
    (size, new_len, best_len, clean): (bool, usize, usize, bool),
) -> bool {
    let grows = size && new_len > best_len.saturating_add(SIZE_PIPELINE_GROWTH);
    let cheap = spills <= plain_spills || spills_ok;
    cheap && !grows && clean
}

// ENGMODEL-LINKS: TR-CCF-PIPELINE-PAYS, EVT-SM-CCF-PIPELINE-PAYS
// TRLC-LINKS: REQ-TC-053, REQ-TC-218
/// The allocation of `trial` if it is kept against `best`: no more spill slots than the
/// plain function, or spill code costing less than half the saving, no growth beyond the
/// size bound, and clean SIMD regions (a spill in SIMD mode moves two words,
/// simd::regions_clean; random seeds 59410, 74031). A trial whose allocation fails is
/// rejected like one that spills more.
fn judge_pipelined(base: &MFunc, trial: &[u32], best: &Best) -> Option<Kept> {
    let l = *trial.last()?;
    let ((mf, used, spills, cost), pre_lens) =
        pipe_alloc_with_pre(base, &|x| trial.contains(&x)).ok()?;
    // What the pipelined loop saves per pass against the best version so far, weighted
    // by its scaled frequency, against the spill code it costs (SHARC_CC_PIPE_SPILL_COST=0: off).
    let gain = loop_gain((&best.pre_lens, &pre_lens), &mf, l);
    let extra = cost.saturating_sub(best.cost);
    let grows = best.size && mf.insts.len() > best.mf.insts.len() + SIZE_PIPELINE_GROWTH;
    let clean = simd::regions_clean(&mf);
    if std::env::var_os("SHARC_CC_DUMP").is_some() {
        eprintln!(
            "pipelined loop {}: spills {} (plain {}), grows {}, clean {}, spill cost {} (best {}), gain {}",
            l, spills, best.plain_spills, grows, clean, cost, best.cost, gain
        );
    }
    let keep = accept_pipelined(
        (spills, best.plain_spills),
        spills_pay(extra, gain),
        (best.size, mf.insts.len(), best.mf.insts.len(), clean),
    );
    // Compare schedules against the same number of input iterations. A
    // deeper pipeline processes some of them in its fill and drain.
    let deepened = target::five_stage() && !sched::paired(l) && sched::varied(l);
    let score = if keep && deepened {
        loop_gain((&best.pre_lens, &pre_lens), &best.mf, l)
    } else {
        gain
    };
    keep.then_some((mf, used, cost, pre_lens, score as i64 - 2 * extra as i64))
}

// TRLC-LINKS: REQ-TC-053
/// A trial allocation's result; `None` for one that would spill a ring's index register
/// (`regalloc::CIRC_SPILLED`): that trial is not taken.
fn trial_ok<T>(r: Result<T, Unsupported>) -> Result<Option<T>, Unsupported> {
    match r {
        Err(e) if regalloc::circ_spilled(&e) => Ok(None),
        r => r.map(Some),
    }
}

// TRLC-LINKS: REQ-TC-202
/// The candidates rotated by a seeded amount (`-fsearch-seed`; unchanged for seed 0).
fn seed_rotate(mut v: Vec<u32>) -> Vec<u32> {
    let k = seed::pick(v.len());
    v.rotate_left(k);
    v
}

// TRLC-LINKS: REQ-TC-052
/// Compiles a module to assembly text in the agreed `sharc-as` dialect (with the hooks the
/// environment enables; none by default).
pub fn compile(m: &Module) -> Result<String, Unsupported> {
    peep::with_ret_fill(peep::ret_fill_from_env(), || {
        seed::with(seed::from_env(), || {
            dagsplit::with_same_loads(dagsplit::same_loads_from_env(), || {
                compile_with(m, &hooks::Active::for_opts(&driver::Opts::default()))
            })
        })
    })
}

// TRLC-LINKS: REQ-TC-052
/// [`compile`] with the active hooks.
pub fn compile_with(m: &Module, hk: &hooks::Active) -> Result<String, Unsupported> {
    let (lm, funcs) = compile_mir_with(m, hk)?;
    Ok(emit(&lm, &funcs))
}

// TRLC-LINKS: REQ-TC-052
/// [`compile`] with the driver's options: the hooks they enable and `-fwcet-info`.
pub fn compile_opts(m: &Module, o: &driver::Opts) -> Result<String, Unsupported> {
    let (lm, funcs) = with_settings(o, || {
        compile_mir_ipra(m, &hooks::Active::for_opts(o), o.ipa_ra())
    })?;
    Ok(finish_asm(&lm, &funcs, o))
}

// TRLC-LINKS: REQ-TC-171, REQ-TC-162, REQ-TC-163
/// Assembly text of a compiled module with the driver's options (`-fwcet-info`, the seed
/// line). SHARC+ output starts with `.strict_loop_tails`: sharc-as then rejects a CALL among
/// the last five or `IF NOT LCE` among the last eleven instructions of a loop (PRM 4-40, 4-41),
/// which compiled code never needs (`peep::finish_loops`).
pub fn finish_asm(lm: &Module, funcs: &[MFunc], o: &driver::Opts) -> String {
    // The target spells some instructions (mir `call_text`).
    let records = emit::Records {
        wcet_info: o.wcet_info,
        data_sections: o.data_sections,
    };
    let mut asm = target::with(o.cpu, || emit_with(lm, funcs, records));
    if o.cpu.core() == sharc_isa::target::Core::SharcPlus {
        asm.insert_str(0, "    .strict_loop_tails;\n");
    }
    asm.insert_str(0, &float_size_directives(lm.float_abi));
    // A seeded build records its seed (same source and seed: the same output).
    if o.search_seed != 0 {
        format!("// sharc-cc -fsearch-seed={}\n{}", o.search_seed, asm)
    } else {
        asm
    }
}

// TRLC-LINKS: REQ-TC-1465
/// The `.double_size` and `.long_double_size` lines of the floating formats the module's
/// interface depends on, for the formats other than IEEE single (the default `-fdouble=32`,
/// whose listings stay as they were; the driver records that format in the objects it
/// assembles itself, crate::driver::to_asm_abi).
pub fn float_size_directives(abi: sir::FloatAbi) -> String {
    let mut s = String::new();
    for (dir, bits) in [
        (".double_size", abi.double),
        (".long_double_size", abi.long_double),
    ] {
        if bits != 0 && bits != 32 {
            s.push_str(&format!("    {dir} {bits};\n"));
        }
    }
    s
}

// TRLC-LINKS: REQ-TC-226
/// Runs `f` with the backend settings of the driver's options (return-slot fill, search
/// seed, DAG same-register loads).
pub fn with_settings<T>(o: &driver::Opts, f: impl FnOnce() -> T) -> T {
    target::with(o.cpu, || {
        peep::with_ret_fill(!o.no_fill_ret_slot, || {
            seed::with(o.search_seed, || {
                dagsplit::with_same_loads(o.dag_same_loads, f)
            })
        })
    })
}

/// Solver time per guard obligation of the clocking pass (update mode), in milliseconds.
const CLOCK_OBLIGATION_MS: u64 = 20_000;

// TRLC-LINKS: REQ-TC-796, REQ-TC-797
/// The prover of the clocking pass's guard obligations: the proof ledger
/// (`sir_smt::ledger`). A compile starts no solver: an obligation that is not recorded is
/// not discharged (the pass keeps its exact rows) and a warning names it. Only
/// `SIR_PROOFS_UPDATE=1` proves (`sir_smt::oblige`) and records what is missing.
fn clock_obligation(f: &sir::Function) -> bool {
    use sir_smt::ledger::Verdict;
    let v = sir_smt::ledger::decide(f, CLOCK_OBLIGATION_MS);
    let name = sir_smt::ledger::name_of(f);
    match v {
        Verdict::Recorded => {}
        Verdict::Proved => eprintln!("sharc-cc: note: guard obligation {name} proved and recorded"),
        Verdict::Missing => eprintln!(
            "sharc-cc: warning: guard obligation {name} is not in the proof ledger; the exact \
             guard rows are kept (SIR_PROOFS=FILE SIR_PROOFS_UPDATE=1 proves and records it)"
        ),
        Verdict::Refused => eprintln!(
            "sharc-cc: warning: guard obligation {name} was not discharged; the exact guard \
             rows are kept"
        ),
    }
    v.discharged()
}

// TRLC-LINKS: REQ-TC-868
/// The prover of the clocking pass's *questions* (`sir::clock::set_asker`): the proof
/// ledger again, but a no is an answer (the pass then takes its other form, which has its
/// own obligation), so nothing is reported for it; update mode records the no as well and
/// asks no solver for it again.
fn clock_question(f: &sir::Function) -> bool {
    let v = sir_smt::ledger::ask(f, CLOCK_OBLIGATION_MS);
    if v == sir_smt::ledger::Verdict::Proved {
        let name = sir_smt::ledger::name_of(f);
        eprintln!("sharc-cc: note: guard question {name} proved and recorded");
    }
    v.discharged()
}

// TRLC-LINKS: REQ-TC-200, REQ-TC-203, REQ-TC-1334
/// `sir::opt::optimize` with the hooks: observers see every pass, and the
/// [`hooks::Point::AfterSirOpt`] passes run after it (with the settings' defaults of the CPU).
pub fn optimize_with(m: &mut Module, o: &driver::Opts, hk: &hooks::Active) -> Result<(), String> {
    sir::clock::settings::with_cpu(o.cpu, || {
        clockk::with(o.cpu, || {
            sir::laneinterleave::with_wide_simd(!o.cpu.has_dp(), || optimize_sir(m, hk))
        })
    })?;
    hk.run_ir(hooks::Point::AfterSirOpt, m, o)
}

// TRLC-LINKS: REQ-TC-203
// ENGMODEL-LINKS: STATE-SIROPT-DONE, STATE-SIROPT-REJECTED, TR-SIROPT-ACCEPTED, TR-SIROPT-REJECTED, TR-SIROPT-FAIL-EARLY, TR-SIROPT-FAIL-CLEANUP, TR-SIROPT-FAIL-LOOPS, TR-SIROPT-FAIL-MEMORY, TR-SIROPT-FAIL-INDUCTION, TR-SIROPT-FAIL-LATE, EVT-SM-SIROPT-OBSERVER-FAILED, EVT-SM-SIROPT-FINISHED
/// The `sir` passes of [`optimize_with`] (observed), without the module-level hooks after
/// them (crate::wp runs those once its imported functions are removed again); functions
/// nothing refers to any more are removed at the end.
// TRLC-LINKS: REQ-TC-521, REQ-TC-948
pub fn optimize_sir(m: &mut Module, hk: &hooks::Active) -> Result<(), String> {
    optimize_sir_with_imports(m, hk, None)
}

// TRLC-LINKS: REQ-TC-203, REQ-TC-457
fn optimize_sir_with_imports(
    m: &mut Module,
    hk: &hooks::Active,
    imports: Option<(&std::collections::BTreeSet<String>, usize)>,
) -> Result<(), String> {
    if sir::clock::wanted(m) {
        sir::clock::set_prover(clock_obligation);
        sir::clock::set_asker(clock_question);
        // Before any function is optimised: who writes the words of an instance with a
        // reserve (docs/design/clocking.md 4.16).
        sir::clock::survey(m);
    }
    if hk.observing() {
        // The first failure is kept; the remaining passes still run (the IR stays valid).
        let mut err: Option<String> = None;
        let mut cb = |e: &sir::opt::OptEvent| {
            if err.is_some() {
                return;
            }
            let r = match e {
                sir::opt::OptEvent::Function {
                    pass,
                    before,
                    after,
                    module,
                    witness,
                } => hk.notify(&hooks::Event::SirFunction {
                    pass,
                    before,
                    after,
                    module,
                    witness: *witness,
                }),
                sir::opt::OptEvent::Module {
                    pass,
                    before,
                    after,
                } => hk.notify(&hooks::Event::SirModule {
                    pass,
                    before,
                    after,
                }),
            };
            if let Err(x) = r {
                err = Some(x);
            }
        };
        sir::opt::optimize_with_imports(m, Some(&mut cb), imports);
        if let Some(e) = err {
            return Err(e);
        }
    } else {
        sir::opt::optimize_with_imports(m, None, imports);
    }
    // A kernel search stopped by the engine's safety cap fails the compilation (REQ-TC-898).
    if let Some(note) = clockk::take_capped() {
        return Err(format!(
            "error: the kernel engine's wall-clock safety cap stopped a kernel search ({note}); \
             lower SIR_CLOCK_EXACT"
        ));
    }
    // The exact iterations of loops bound to kernels (REQ-TC-834; off by default).
    clockk::finish(m);
    // `static` functions no call or address refers to any more (the headers' inline helpers).
    sir::opt::remove_unused_functions(m);
    Ok(())
}

// TRLC-LINKS: REQ-TC-051, REQ-TC-226
/// Compiles C source to `sir` (frontend `cfront`), with the IR optimisations applied.
pub fn c_to_sir(src: &str, file: &str, o: &driver::Opts) -> Result<Module, String> {
    target::with(o.cpu, || {
        let mut m = c_lower(src, file, o)?;
        optimize_with(&mut m, o, &hooks::Active::for_opts(o))
            .map_err(|e| format!("{}: {}", file, e))?;
        Ok(m)
    })
}

// TRLC-LINKS: REQ-TC-051
/// The frontend options of the driver's options.
fn cfront_options(o: &driver::Opts) -> cfront::Options {
    cfront::Options {
        include_dirs: o
            .include_dirs
            .iter()
            .map(std::path::PathBuf::from)
            .collect(),
        reads: o.reads.clone(),
        defines: driver::target_defines(o),
        undefines: driver::target_undefines(o),
        double: o.double,
        long_double: o.long_double,
        opt_size: o.opt_size,
        no_opt: o.no_opt,
        no_unroll: o.no_unroll,
        no_version: o.no_version,
        no_inline: o.no_inline,
        no_simd: o.no_simd,
        no_pipeline: o.no_pipeline,
        circbuf: o.circbuf,
        split_streams: o.split_streams,
        internal_pointers: o.internal_pointers,
        no_index_spans: o.no_index_spans,
        no_wrapped_rings: o.no_wrapped_rings,
        wcet_safe: o.wcet_safe,
        ..Default::default()
    }
}

// TRLC-LINKS: REQ-TC-051, REQ-TC-391
/// The first half of [`c_to_sir`]: C source lowered to `sir` (and the `-fprofile-use`
/// attributes applied), not yet optimised.
pub fn c_lower(src: &str, file: &str, o: &driver::Opts) -> Result<Module, String> {
    let opts = cfront_options(o);
    let tu = cfront::parse(src, file, &opts).map_err(|ds| {
        ds.iter()
            .map(|d| d.to_string())
            .collect::<Vec<_>>()
            .join("\n")
    })?;
    for w in &tu.warnings {
        driver::say(&w.to_string());
    }
    let how = cfront::lower::Lowering {
        debug_locs: o.debug,
        array_marks: o.array_marks,
        fast_math: o.fast_math,
    };
    let mut m = cfront::lower::lower_as(&tu, how).map_err(|e| e.to_string())?;
    if o.approx_sqrt {
        sirin::approx_sqrt(&mut m);
    }
    sir::verify_module(&m)
        .map_err(|e| format!("{}: internal error after lowering: {}\n{}", file, e, m))?;
    apply_profile(&mut m, &tu, (file, o))?;
    Ok(m)
}

// TRLC-LINKS: REQ-TC-051, REQ-TC-391
/// Applies `-fprofile-use` attributes to `m` when a profile is loaded, preserving functions
/// whose speed or size an attribute fixes.
fn apply_profile(
    m: &mut Module,
    tu: &cfront::ast::TranslationUnit,
    (file, o): (&str, &driver::Opts),
) -> Result<(), String> {
    let Some(u) = o.profile.as_ref().filter(|u| u.loaded) else {
        return Ok(());
    };
    let explicit: std::collections::BTreeSet<String> = tu
        .symbols
        .iter()
        .filter(|s| {
            s.attrs
                .iter()
                .any(|a| matches!(a.name.as_str(), "hot" | "cold" | "optimize"))
        })
        .map(|s| cfront::lower::c_name(&s.name))
        .collect();
    let stem = std::path::Path::new(file)
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or(file);
    let unit = profile::File {
        stem,
        explicit: &|n| explicit.contains(n),
    };
    for w in profile::apply(m, u, &unit) {
        if o.werror_profile {
            return Err(format!("{}: error: {}", file, w));
        }
        driver::say(&format!("{file}: warning: {w}"));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use mir::{Addr, Reg, MI};

    // TRLC-LINKS: REQ-TC-1370
    /// A PM-bus conflict that a three-pass inner loop holds, but whose set the outer loop loads
    /// twice more, misses once per entry of the inner loop (the outer loop's ten passes); with
    /// the outer loop holding it too, once per entry of the outer loop.
    #[test]
    fn a_cached_conflict_misses_once_per_entry_of_its_loop() {
        let pm = |r: u8| MI::Ld(Reg::R(r), true, Addr::Off(Reg::I(8), 0));
        let nops = |n: usize| vec![MI::Nop; n];
        // Words: outer DO 0, A 1 (fetch 3), inner DO 32, B 33 (fetch 35), C 49 (fetch 51).
        let func = |c: MI| MFunc {
            insts: [
                vec![MI::Do(Reg::R(0), 1), pm(1)],
                nops(29),
                vec![MI::Li(Reg::R(2), mir::Imm::Num(3)), MI::Do(Reg::R(2), 2)],
                vec![pm(3), MI::Nop, MI::LoopEnd(2)],
                nops(14),
                vec![c, MI::Nop, MI::LoopEnd(1), MI::Ret],
            ]
            .concat(),
            ..Default::default()
        };
        let b = 33;
        target::with(sharc_isa::target::Cpu::Adsp2146x, || {
            let mf = func(pm(4));
            let freq = regalloc::estimate_frequencies(&mf);
            assert_eq!((freq[1], freq[b]), (10, 30));
            let cached = pm_cached(&mf);
            assert!(cached[b] && !cached[1]);
            let first = pm_first_misses(&mf, &freq);
            assert_eq!((first[b], first[1]), (10, 0));
            // Without C the outer loop holds B too: one miss per entry of the outer loop.
            let mf = func(MI::Nop);
            let first = pm_first_misses(&mf, &regalloc::estimate_frequencies(&mf));
            assert_eq!((first[b], first[1]), (1, 1));
        });
    }

    // TRLC-LINKS: REQ-TC-052
    /// A first allocation in least-recently-freed order is finished when estimated faster,
    /// equal or up to the margin slower (rotary 2146x: +1.5 per mille), not beyond it
    /// (tape_echo 2146x: +2.5 %), and the comparison does not overflow.
    #[test]
    fn lru_finished_within_margin() {
        assert_eq!(lru_verdict(9783, 9768), LruVerdict::Close);
        assert_eq!(lru_verdict(9986, 10_000), LruVerdict::Close);
        assert_eq!(
            lru_verdict(1000 + LRU_MARGIN_PERMILLE, 1000),
            LruVerdict::Close
        );
        assert_eq!(lru_verdict(u64::MAX, u64::MAX), LruVerdict::Close);
    }

    // TRLC-LINKS: REQ-TC-220
    /// A close call keeps the runner-up after the choice (tape_echo 2146x's hard-wired M
    /// at +0.3 %); a clear one keeps only the choice.
    #[test]
    fn close_choice_keeps_runner_up() {
        let choice = |cost: (u64, u64)| Choice {
            kind: "test",
            name: "f",
            cost,
            est: cost.0 <= cost.1,
            ctx: None,
        };
        assert_eq!(
            choice((6369, 6349)).runners_up("alt", "cur"),
            ["cur", "alt"]
        );
        assert_eq!(
            choice((6300, 6349)).runners_up("alt", "cur"),
            ["alt", "cur"]
        );
        assert_eq!(choice((6369, 6914)).runners_up("alt", "cur"), ["alt"]);
        assert_eq!(choice((u64::MAX, 0)).runners_up("alt", "cur"), ["cur"]);
    }

    // TRLC-LINKS: REQ-TC-175, REQ-TC-341
    /// The pressure-aware order is kept from 3 per mille cheaper (trk 2146x: 7094 against
    /// 7131), not at less (trk 2156x: 7696 against 7703; rotary 2146x: 5495 against 5503).
    #[test]
    fn press_kept_only_when_clearly_cheaper() {
        assert!(press_clearly_cheaper(7094, 7131));
        assert!(!press_clearly_cheaper(7696, 7703));
        assert!(!press_clearly_cheaper(5495, 5503));
        assert!(!press_clearly_cheaper(6139, 6119));
    }

    // TRLC-LINKS: REQ-TC-052
    /// From -0.15 % down the first allocation decides (shimmer 2146x: -0.19 %).
    #[test]
    fn lru_clear_below_threshold() {
        assert_eq!(lru_verdict(12299, 12322), LruVerdict::Clear);
        assert_eq!(lru_verdict(9985, 10_000), LruVerdict::Clear);
        assert_eq!(lru_verdict(0, u64::MAX), LruVerdict::Clear);
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-095
    /// On SHARC+ a body counts the stall of a float result read by the next computation,
    /// across the back edge too; on the ADSP-2146x it counts none.
    #[test]
    fn body_stalls_count_two_cycle_results_on_sharc_plus() {
        let (a, b, c) = (Reg::R(0), Reg::R(1), Reg::R(2));
        let mul = MI::Comp(None, mir::Comp::Op2(mir::Op2::FMul, a, b, c));
        let add = MI::Comp(None, mir::Comp::Op2(mir::Op2::FAdd, b, a, a));
        let mf = MFunc::default();
        let body = [&mul, &add];
        let plus = target::with(sharc_isa::target::Cpu::Adsp2156x, || {
            body_result_stalls(&mf, &body)
        });
        // FMul -> FAdd reads R0; FAdd -> FMul (next pass) reads R1.
        assert_eq!(plus, 2);
        let base = target::with(sharc_isa::target::Cpu::Adsp2146x, || {
            body_result_stalls(&mf, &body)
        });
        assert_eq!(base, 0);
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-696
    /// A plan with bases taken apart is kept without added spill cost; with it, only when the
    /// packed estimate is lower (two empty functions: equal, so not kept).
    #[test]
    fn apart_plan_with_more_spill_cost_needs_lower_estimate() {
        let best = Best {
            mf: MFunc::default(),
            used: Default::default(),
            cost: 3,
            pre_lens: Default::default(),
            plain_spills: 0,
            size: false,
        };
        let kept = |cost| {
            (
                MFunc::default(),
                Default::default(),
                cost,
                Default::default(),
                1,
            )
        };
        assert!(apart_pays(&kept(3), &best));
        assert!(!apart_pays(&kept(4), &best));
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-220
    /// A small function's clear verdict is confirmed on the finished code (an
    /// application's delay function: 969 vs 976 at 432 instructions); a large one's stands.
    #[test]
    fn lru_clear_confirmed_when_small() {
        let clear = lru_verdict(969, 976);
        assert_eq!(clear, LruVerdict::Clear);
        assert_eq!(lru_confirmed(clear, 432), LruVerdict::Close);
        assert_eq!(lru_confirmed(clear, LRU_CONFIRM_INSTS), LruVerdict::Clear);
        assert_eq!(lru_confirmed(LruVerdict::Far, 10), LruVerdict::Far);
    }

    // TRLC-LINKS: REQ-TC-052
    /// Beyond the margin the second compilation is spared (tape_echo 2146x: +2.5 %).
    #[test]
    fn lru_spared_beyond_margin() {
        assert_eq!(
            lru_verdict(1001 + LRU_MARGIN_PERMILLE, 1000),
            LruVerdict::Far
        );
        assert_eq!(lru_verdict(8648, 8436), LruVerdict::Far);
    }

    // TRLC-LINKS: REQ-TC-547
    /// An index register write followed by two loads through it costs the stall of each
    /// (2146x: two cycles for the next instruction, one for the one after).
    #[test]
    fn every_dag_use_stalls() {
        let (i4, r0) = (Reg::I(4), Reg::R(0));
        let set = MI::Mov(None, i4, Reg::R(4));
        let read = MI::Ld(r0, false, Addr::Off(i4, 1));
        let first = dag_stall(&set, &[Some(&read), None]);
        let second = dag_stall(&set, &[None, Some(&read)]);
        assert_eq!(dag_stall(&set, &[Some(&read), Some(&read)]), first + second);
        assert!(second > 0);
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-547
    /// The instruction after a call's linkage runs right after the callee's RFRAME, which
    /// loads I6 and I7: a frame access there or one later stalls (svf_voices -Os: one cycle
    /// per call), an access through another register does not.
    #[test]
    fn call_return_reloads_frame_pointers() {
        let link = MI::St(
            Reg::Sys(mir::Sys::Pc),
            false,
            Addr::Post(Reg::I(7), Reg::M(7)),
        );
        let slot = MI::Ld(Reg::R(1), false, Addr::Off(Reg::I(6), -16));
        let other = MI::Ld(Reg::R(0), false, Addr::Off(Reg::I(0), 0));
        assert!(dag_stall(&link, &[None, Some(&slot)]) > 0);
        assert!(dag_stall(&link, &[Some(&slot), None]) > 0);
        assert_eq!(dag_stall(&link, &[Some(&other), Some(&other)]), 0);
        let push = MI::St(Reg::R(2), false, Addr::Post(Reg::I(7), Reg::M(7)));
        assert!(dag_stall(&link, &[Some(&push), None]) > 0);
    }

    // TRLC-LINKS: REQ-TC-466
    /// A post-modify update is no DAG register load: the next access through the register
    /// does not stall; a load of the register (and a MODIFY) does.
    #[test]
    fn post_modify_updates_do_not_stall() {
        let (i2, r1) = (Reg::I(2), Reg::R(1));
        let read = MI::Ld(r1, false, Addr::PostImm(i2, 1));
        assert_eq!(dag_stall(&read, &[Some(&read), Some(&read)]), 0);
        let set = MI::Modify(i2, Reg::I(6), -4);
        assert!(dag_stall(&set, &[Some(&read), None]) > 0);
        let load = MI::Ld(i2, false, Addr::Off(Reg::I(6), -4));
        assert!(dag_stall(&load, &[Some(&read), None]) > 0);
    }

    // TRLC-LINKS: REQ-TC-536
    /// A modify register loaded right before `Ia = MODIFY(Ib, Mc)` stalls it (shaper_tanh:
    /// two cycles per sample the estimate did not see), as does an index register before a
    /// conditional access through it.
    #[test]
    fn modify_by_register_and_conditional_accesses_stall() {
        let (m1, i5, r14) = (Reg::M(1), Reg::I(5), Reg::R(14));
        let set = MI::Mov(None, m1, r14);
        let modify = MI::ModifyM(i5, Reg::I(2), m1);
        assert!(dag_stall(&set, &[Some(&modify), None]) > 0);
        let set_i = MI::Modify(i5, Reg::I(6), -4);
        let cond = MI::LdC(Reg::R(1), false, Addr::Off(i5, 0));
        assert!(dag_stall(&set_i, &[Some(&cond), None]) > 0);
    }
}
