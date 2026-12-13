#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-3.0-or-later
# Run every job of this repository's GitHub Actions workflows on this machine, one job at a time,
# under a memory cap: the CI of a commit while Actions is unavailable, and a check
# of the heavy weekly jobs on demand (ADR "CI minutes").
#
#   scripts/ci-local.sh                 all jobs of all workflows (as a manual dispatch would)
#   scripts/ci-local.sh rust lint       only these jobs
#
# Layout: the sibling repository next to this one, as CI checks it out (../open-sharc-sim).
# `uses:` steps (checkout, toolchain and tool installers, caches,
# artifacts) are skipped: the tools must be installed locally. Steps that need sudo or a secret are
# skipped and reported. A job whose `if:` names events runs as a manual dispatch would.
# Environment: CI_LOCAL_OUT (logs; default ../ci-local/<repo>-<sha>), CI_LOCAL_MEM (default 4G),
# CI_LOCAL_TIMEOUT (minutes per job, default 120). Builds go to each workspace's target/, as in CI.
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
if [ -z "${CI_LOCAL_CAPPED:-}" ] && command -v systemd-run >/dev/null; then
    export CI_LOCAL_CAPPED=1
    exec systemd-run --user --scope -q -p MemoryMax="${CI_LOCAL_MEM:-4G}" -p MemorySwapMax=0 \
        nice -n 19 ionice -c3 "$0" "$@"
fi
export CI_LOCAL_CAPPED=1 CARGO_BUILD_JOBS=${CARGO_BUILD_JOBS:-2}
exec python3 - "$ROOT" "$@" <<'PY'
import os, re, subprocess, sys, tempfile, time, itertools
import yaml

root = sys.argv[1]; only = set(sys.argv[2:])
ws = os.path.dirname(root); repo = os.path.basename(root)
sha = subprocess.run(["git", "-C", root, "rev-parse", "--short=7", "HEAD"], capture_output=True, text=True).stdout.strip()
dirty = subprocess.run(["git", "-C", root, "status", "--porcelain", "--untracked-files=no"], capture_output=True, text=True).stdout.strip()
out = os.environ.get("CI_LOCAL_OUT") or os.path.join(ws, "ci-local", f"{repo}-{sha}")
os.makedirs(out, exist_ok=True)
# as in CI, every workspace builds into its own target/ (workflows find tools there, e.g.
# open-sharc-toolchain/target/release); the checkouts must be on disk, not in /tmp
os.environ.pop("CARGO_TARGET_DIR", None)
limit = int(os.environ.get("CI_LOCAL_TIMEOUT", "120")) * 60

def subst(text, env, matrix):
    """Replace the ${{ }} expressions CI steps use; None if one is not known here."""
    bad = []
    def rep(m):
        e = m.group(1).strip()
        if e.startswith("env."): return env.get(e[4:], "")
        if e.startswith("matrix."): return str(matrix.get(e[7:], ""))
        if e in ("strategy.job-index", "strategy.job-total"): return str(strategy[e[9:]])
        if e == "github.workspace": return ws
        if e == "github.event_name": return "workflow_dispatch"
        if e in ("github.ref", "github.ref_name"): return "main"
        if e == "github.sha": return sha
        if e == "runner.os": return "Linux"
        if e == "runner.temp": return tempfile.gettempdir()
        m2 = re.fullmatch(r"\((.*)\)\s*&&\s*'([^']*)'\s*\|\|\s*'([^']*)'", e)
        if m2: return m2.group(2) if "workflow_dispatch" in m2.group(1) or "schedule" in m2.group(1) else m2.group(3)
        bad.append(e); return ""
    r = re.sub(r"\$\{\{(.*?)\}\}", rep, str(text))
    return None if bad else r

results = []
wfs = sorted(f for f in os.listdir(os.path.join(root, ".github/workflows")) if f.endswith((".yml", ".yaml")))
for wf in wfs:
    d = yaml.safe_load(open(os.path.join(root, ".github/workflows", wf)))
    wenv = {k: str(v) for k, v in (d.get("env") or {}).items()}
    for name, job in (d.get("jobs") or {}).items():
        label = f"{wf}:{name}"
        if only and name not in only: continue
        if "uses" in job:
            results.append((label, "SKIP", "calls another workflow (run as its own entry)")); continue
        cond = str(job.get("if", ""))
        if "github.event_name" in cond and "workflow_dispatch" not in cond and "schedule" not in cond:
            results.append((label, "SKIP", f"if: {cond}")); continue
        mx = (job.get("strategy") or {}).get("matrix") or {}
        keys = [k for k in mx if k not in ("include", "exclude")]
        combos = [dict(zip(keys, v)) for v in itertools.product(*[mx[k] for k in keys])] or [{}]
        for index, matrix in enumerate(combos):
            strategy = {"job-index": index, "job-total": len(combos)}   # read by subst
            lab = label + (f"[{','.join(map(str, matrix.values()))}]" if matrix else "")
            env = dict(os.environ); env.update(wenv)
            jtmp = tempfile.mkdtemp(prefix="ci-local-")
            env.update({"GITHUB_WORKSPACE": ws, "GITHUB_ACTIONS": "", "CI": "true", "RUNNER_TEMP": jtmp,
                        "GITHUB_STEP_SUMMARY": os.path.join(jtmp, "summary.md"), "GITHUB_OUTPUT": os.path.join(jtmp, "output"),
                        "GITHUB_EVENT_NAME": "workflow_dispatch", "GITHUB_SHA": sha, "GITHUB_REF_NAME": "main"})
            env.update({k: subst(v, env, matrix) or "" for k, v in (job.get("env") or {}).items()})
            jdir = ((job.get("defaults") or {}).get("run") or {}).get("working-directory")
            own = [st for st in job.get("steps") or [] if str(st.get("uses", "")).startswith("actions/checkout") and not (st.get("with") or {}).get("repository")]
            if jdir is None and own and not (own[0].get("with") or {}).get("path"):
                jdir = root
            log = os.path.join(out, re.sub(r"[^A-Za-z0-9_.-]+", "_", lab) + ".log")
            skipped, envnotes, status, t0 = [], [], "PASS", time.time()
            with open(log, "w") as lf:
                for i, st in enumerate(job.get("steps") or []):
                    sname = st.get("name") or st.get("uses") or f"step {i}"
                    if "uses" in st: skipped.append(f"uses {st['uses'].split('@')[0]}"); continue
                    run = st.get("run")
                    if run is None: continue
                    senv = dict(env); senv.update({k: subst(v, env, matrix) or "" for k, v in (st.get("env") or {}).items()})
                    if "secrets." in str(st.get("env", "")) + run:
                        skipped.append(f"'{sname}' (needs a secret)"); continue
                    if re.search(r"\bsudo\b", run):
                        skipped.append(f"'{sname}' (needs sudo)"); continue
                    if st.get("if") and "github.event_name" not in str(st["if"]) and "always()" not in str(st["if"]):
                        skipped.append(f"'{sname}' (if: {st['if']})"); continue
                    script = subst(run, senv, matrix)
                    if script is None:
                        skipped.append(f"'{sname}' (unknown expression)"); continue
                    wd = st.get("working-directory") or jdir or "."
                    wd = subst(wd, senv, matrix) or "."
                    cwd = wd if os.path.isabs(wd) else os.path.join(ws, wd)
                    gp, ge = tempfile.mktemp(), tempfile.mktemp()
                    senv["GITHUB_PATH"], senv["GITHUB_ENV"] = gp, ge
                    lf.write(f"\n=== {sname} (in {os.path.relpath(cwd, ws)})\n"); lf.flush()
                    left = limit - (time.time() - t0)
                    try:
                        rc = subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", script], cwd=cwd, env=senv, stdin=subprocess.DEVNULL, stdout=lf, stderr=subprocess.STDOUT, timeout=max(left, 1)).returncode
                    except subprocess.TimeoutExpired:
                        rc = "timeout"
                    for f, apply in ((gp, lambda l: env.__setitem__("PATH", l + ":" + env["PATH"])),
                                     (ge, lambda l: env.__setitem__(*l.split("=", 1)) if "=" in l else None)):
                        if os.path.exists(f):
                            for l in open(f).read().splitlines():
                                if l.strip(): apply(l.strip())
                            os.unlink(f)
                    if rc == 127:
                        # a tool installer that is missing here: go on, the tool may be installed
                        envnotes.append(sname); lf.write("(command not found: going on)\n"); continue
                    if rc != 0:
                        status = f"FAIL ({sname}: {'timeout' if rc == 'timeout' else 'exit ' + str(rc)})"; break
            if envnotes and status == "PASS":
                status = "ENV-PASS"
            note = f"{int(time.time() - t0)} s; log {log}" + (f"; command not found in: {', '.join(envnotes)}" if envnotes else "") + (f"; skipped: {', '.join(skipped)}" if skipped else "")
            results.append((lab, status, note))
            print(f"{lab}: {status}  ({note})", flush=True)

fails = [r for r in results if r[1].startswith("FAIL")]
envs = [r for r in results if r[1] == "ENV-PASS"]
passed = [r for r in results if r[1] in ("PASS", "ENV-PASS")]
print(f"\nci-local {repo} {sha}{' (dirty)' if dirty else ''}: {len(passed)} pass ({len(envs)} with an installer missing here), "
      f"{len(fails)} fail, {len(results) - len(passed) - len(fails)} skipped"
      + ("; FAILED: " + ", ".join(r[0] for r in fails) if fails else ""))
for r in results:
    if r[1] == "SKIP": print(f"  {r[0]}: SKIP ({r[2]})")
    if r[1] == "ENV-PASS": print(f"  {r[0]}: passes; {r[2].split('; ')[2] if r[2].count('; ') >= 2 else ''}")
sys.exit(1 if fails else 0)
PY
