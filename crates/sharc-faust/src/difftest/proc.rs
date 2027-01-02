// ENGMODEL-OWNER-UNIT: FU-TC-BENCH
//! Child processes with a time limit (Faust, sharc-bench, the x86 builds).

use std::io::Read;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

/// A finished process.
#[derive(Debug)]
pub struct Output {
    /// Exit status 0.
    pub ok: bool,
    /// `exit N`, or `exit -S` for signal S.
    pub status: String,
    pub stdout: String,
    pub stderr: String,
}

/// How a run ended.
#[derive(Debug)]
pub enum Ran {
    Done(Output),
    /// Killed at the time limit.
    Timeout,
    /// The program could not be started.
    Error(String),
}

// TRLC-LINKS: REQ-TC-070
/// Reads a pipe to its end on a thread of its own (so that neither pipe fills).
fn drain(p: Option<impl Read + Send + 'static>) -> std::thread::JoinHandle<String> {
    std::thread::spawn(move || {
        let mut b = Vec::new();
        if let Some(mut p) = p {
            let _ = p.read_to_end(&mut b);
        }
        String::from_utf8_lossy(&b).into_owned()
    })
}

// TRLC-LINKS: REQ-TC-070
/// The signal that ended a process, where the platform has signals.
fn signal(st: std::process::ExitStatus) -> Option<i32> {
    #[cfg(unix)]
    {
        std::os::unix::process::ExitStatusExt::signal(&st)
    }
    #[cfg(not(unix))]
    {
        let _ = st;
        None
    }
}

// TRLC-LINKS: REQ-TC-070
/// The status text of an exit status.
fn status_text(st: std::process::ExitStatus) -> String {
    match (st.code(), signal(st)) {
        (Some(c), _) => format!("exit {c}"),
        (None, Some(s)) => format!("exit -{s}"),
        _ => "exit ?".into(),
    }
}

// TRLC-LINKS: REQ-TC-070
/// Runs `c` with its output captured, killed after `limit`.
pub fn run_for(mut c: Command, limit: Duration) -> Ran {
    c.stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut child = match c.spawn() {
        Ok(ch) => ch,
        Err(e) => return Ran::Error(format!("{:?}: {e}", c.get_program())),
    };
    let out = drain(child.stdout.take());
    let err = drain(child.stderr.take());
    let start = Instant::now();
    let st = loop {
        match child.try_wait() {
            Ok(Some(st)) => break st,
            Ok(None) if start.elapsed() >= limit => {
                let _ = child.kill();
                let _ = child.wait();
                return Ran::Timeout;
            }
            Ok(None) => std::thread::sleep(Duration::from_millis(20)),
            Err(e) => return Ran::Error(e.to_string()),
        }
    };
    Ran::Done(Output {
        ok: st.success(),
        status: status_text(st),
        stdout: out.join().unwrap_or_default(),
        stderr: err.join().unwrap_or_default(),
    })
}

// TRLC-LINKS: REQ-TC-070
/// The standard output of `c` run to success within `limit`, or what went wrong.
pub fn stdout_of(c: Command, limit: Duration) -> Result<String, String> {
    let name = c.get_program().to_string_lossy().into_owned();
    match run_for(c, limit) {
        Ran::Done(o) if o.ok => Ok(o.stdout),
        Ran::Done(o) => Err(format!("{name} failed ({}): {}", o.status, o.stderr)),
        Ran::Timeout => Err(format!("{name} timed out")),
        Ran::Error(e) => Err(e),
    }
}
