#!/usr/bin/env python3
# ENGMODEL-OWNER-UNIT: FU-TC-POLICY
# SPDX-License-Identifier: GPL-3.0-or-later
"""Clippy lint ratchet.

Lints we want enforced but that main is not yet clean for live in `lint-ratchet.toml` with a
per-crate count of findings. This script runs clippy with those lints as warnings, counts the
findings per crate, and fails when a count rises above its baseline or a crate without a
baseline gets findings. It fails as well when a count drops, until `--update` has lowered the
baseline (it never raises one): else new findings could take the place of the old ones.
A lint whose baselines are all zero is ready to move into `[workspace.lints]` (or the crate's
own lint table) and out of the ratchet.

Usage: scripts/lint-ratchet.py [--update | --init LINT] [--config lint-ratchet.toml]
"""

import argparse
import collections
import json
import os
import subprocess
import sys
import tomllib


def clippy_cmd(lints, extra_args):
    cmd = ["cargo", "clippy", "--quiet", "--workspace", "--all-targets", "--message-format=json"]
    cmd += extra_args
    cmd += ["--"]
    for lint in lints:
        cmd += ["-W", lint]
    return cmd


def run_clippy(workspace, cmd):
    proc = subprocess.run(cmd, cwd=workspace, stdout=subprocess.PIPE, text=True, check=False)
    if proc.returncode != 0:
        sys.exit(f"lint-ratchet: clippy failed in {workspace} (exit {proc.returncode})")
    return proc.stdout


def compiler_message(line):
    """The compiler message of a line of clippy's JSON output, or None."""
    try:
        msg = json.loads(line)
    except json.JSONDecodeError:
        return None
    return msg if msg.get("reason") == "compiler-message" else None


def finding_key(msg, lints, ids):
    """(lint, crate, file, line, column) of a finding of `lints` in a workspace crate, or None."""
    diag = msg["message"]
    code = (diag.get("code") or {}).get("code")
    if code not in lints:
        return None
    span = next((s for s in diag.get("spans", []) if s.get("is_primary")), None)
    if span is None:
        return None
    crate = ids.get(msg["package_id"])
    if crate is None:  # a path dependency outside this workspace
        return None
    return (code, crate, span["file_name"], span["line_start"], span["column_start"])


def count_findings(output, lints, ids):
    seen = set()
    counts = collections.Counter()
    for line in output.splitlines():
        msg = compiler_message(line)
        key = None if msg is None else finding_key(msg, lints, ids)
        if key is None or key in seen:  # the same finding in the lib and its test target
            continue
        seen.add(key)
        counts[key[:2]] += 1
    return counts


def members(workspace):
    out = subprocess.run(
        ["cargo", "metadata", "--no-deps", "--format-version", "1"],
        cwd=workspace,
        stdout=subprocess.PIPE,
        text=True,
        check=True,
    ).stdout
    meta = json.loads(out)
    ids = set(meta["workspace_members"])
    return {p["id"]: p["name"] for p in meta["packages"] if p["id"] in ids}


def toml_str(s):
    return json.dumps(s)


def lint_lines(lint):
    lines = ["", "[[workspace.lint]]"]
    lines.append(f"name = {toml_str(lint['name'])}")
    lines.append(f"added = {toml_str(lint['added'])}")
    lines.append(f"reason = {toml_str(lint['reason'])}")
    lines.append("crates = [" + ", ".join(toml_str(c) for c in lint["crates"]) + "]")
    lines.append("[workspace.lint.baseline]")
    for crate, n in sorted(lint.get("baseline", {}).items()):
        lines.append(f"{toml_str(crate)} = {n}")
    return lines


def workspace_lines(ws):
    lines = ["", "[[workspace]]"]
    lines.append(f"path = {toml_str(ws['path'])}")
    if ws.get("args"):
        lines.append("args = [" + ", ".join(toml_str(a) for a in ws["args"]) + "]")
    for lint in ws.get("lint", []):
        lines += lint_lines(lint)
    return lines


def write_config(path, cfg):
    lines = list(cfg.get("_header", []))
    for ws in cfg["workspace"]:
        lines += workspace_lines(ws)
    with open(path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")


def parse_args():
    ap = argparse.ArgumentParser()
    ap.add_argument("--config", default="lint-ratchet.toml")
    ap.add_argument("--update", action="store_true", help="lower baselines to the current counts")
    ap.add_argument(
        "--init",
        metavar="LINT",
        help="record the current counts of LINT (or of every lint: all) as its baseline",
    )
    return ap.parse_args()


def read_header(path):
    """The leading comment and blank lines of the config."""
    header = []
    with open(path, encoding="utf-8") as f:
        for line in f:
            if not line.startswith("#") and line.strip():
                break
            header.append(line.rstrip("\n"))
    return header


def load_config(path):
    with open(path, "rb") as f:
        cfg = tomllib.load(f)
    cfg["_header"] = [h for h in read_header(path) if h.strip()]
    return cfg


def ratchet_crate(lint, crate, ctx):
    """Compares the count of `lint` in `crate` with its baseline (updating the baseline for
    --init, and for --update when it went down); returns (failed, lowered)."""
    ws_path, counts, args = ctx
    base = lint["baseline"]
    n = counts.get((lint["name"], crate), 0)
    b = base.get(crate, 0)
    if args.init in (lint["name"], "all"):
        base[crate] = n
        return False, False
    if n > b:
        print(f"FAIL {ws_path}: {lint['name']} in {crate}: {n} (baseline {b})")
        return True, False
    if n < b:
        print(f"down {ws_path}: {lint['name']} in {crate}: {n} (baseline {b})")
        if args.update:
            base[crate] = n
        return False, True
    return False, False


def check_lint(lint, all_crates, ctx):
    """Ratchets one lint over its crates; returns (failed, lowered)."""
    scope = all_crates if lint["crates"] == ["*"] else set(lint["crates"])
    base = lint.setdefault("baseline", {})
    failed = lowered = False
    for crate in sorted(scope):
        f, low = ratchet_crate(lint, crate, ctx)
        failed, lowered = failed or f, lowered or low
    prune_baseline(base, scope)
    total = sum(base.values())
    state = "clean: move it to [workspace.lints]" if total == 0 else f"{total} left"
    print(f"     {ctx[0]}: {lint['name']}: {state}")
    return failed, lowered


def prune_baseline(base, scope):
    """Drops zero baselines and those of crates outside the lint's scope."""
    for crate in [c for c, n in base.items() if n == 0 or c not in scope]:
        del base[crate]


def check_workspace(root, ws, args):
    """Runs clippy on one workspace and ratchets its lints; returns (failed, lowered)."""
    wpath = os.path.join(root, ws["path"])
    lints = ws.get("lint", [])
    if not lints:
        return False, False
    names = [lint["name"] for lint in lints]
    ids = members(wpath)
    all_crates = set(ids.values())
    output = run_clippy(wpath, clippy_cmd(set(names), ws.get("args", [])))
    counts = count_findings(output, set(names), ids)
    failed = lowered = False
    for lint in lints:
        f, low = check_lint(lint, all_crates, (ws["path"], counts, args))
        failed, lowered = failed or f, lowered or low
    return failed, lowered


def finish(args, cfg, outcome):
    failed, lowered = outcome
    if args.update or args.init:
        write_config(args.config, cfg)
    elif lowered:
        print("Counts went down: run scripts/lint-ratchet.py --update and commit lint-ratchet.toml")
        failed = True
    if outcome[0]:
        print("A ratcheted lint has new findings: fix them (or allow one locally with a reason).")
    if failed:
        sys.exit(1)


def main():
    args = parse_args()
    root = os.path.dirname(os.path.abspath(args.config))
    cfg = load_config(args.config)
    failed = lowered = False
    for ws in cfg.get("workspace", []):
        f, low = check_workspace(root, ws, args)
        failed, lowered = failed or f, lowered or low
    finish(args, cfg, (failed, lowered))


if __name__ == "__main__":
    main()
