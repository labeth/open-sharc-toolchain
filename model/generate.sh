#!/usr/bin/env bash
# Validate the engineering model and regenerate model/generated/ (AsciiDoc, decisions, views, trace matrix).
# Needs the engineering-model-go CLIs (engdoc, engview, engtrace, enghealth) at the EMG_COMMIT of
# .github/workflows/ci.yml on PATH or in ~/.local/bin.
set -euo pipefail
cd "$(dirname "$0")/.."
root=$(pwd -P)   # absolute: engdoc skips the code-coverage checks for a relative --code-root
PATH="$PATH:$HOME/.local/bin"   # the CLIs on PATH first (CI installs the pinned ones)
# Model workspace: the nearest engmod.work.yml above the checkout (or ENGMOD_WORK) maps the sibling models
# to their checkouts (this model has no dependencies, so none are needed).
out=model/generated
mkdir -p "$out"
engdoc --model model/engmod.yml --code-root "$root" --out "$out/ARCHITECTURE.adoc" --decisions-out "$out/DECISIONS.adoc"
# engview does not resolve model dependencies: render the views from a copy without cross-model and code references
# (ARCHITECTURE.adoc, rendered by engdoc, has the composed views).
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
cp -r model/*.yml model/*.json model/cue.mod "$tmp/"
if [ -d model/requirements ]; then cp -r model/requirements "$tmp/"; fi
python3 - "$tmp" <<'PY'
import sys, yaml, os, re, glob
d = sys.argv[1]
# YAML 1.2 booleans only, as the engine reads them: the transition key `on` stays a string
class Loader(yaml.SafeLoader): pass
Loader.yaml_implicit_resolvers = {k: [r for r in v if r[0] != "tag:yaml.org,2002:bool"]
                                  for k, v in yaml.SafeLoader.yaml_implicit_resolvers.items()}
Loader.add_implicit_resolver("tag:yaml.org,2002:bool", re.compile(r"^(?:true|True|TRUE|false|False|FALSE)$"), list("tTfF"))
def load(n): return yaml.load(open(os.path.join(d, n)), Loader=Loader)
def save(n, v): open(os.path.join(d, n), "w").write(yaml.safe_dump(v, sort_keys=False))
m = load("engmod.yml"); m["dependencies"] = []; save("engmod.yml", m)
a = load("architecture.yml"); a["architecture"].pop("composition", None); save("architecture.yml", a)
b = load("behavior.yml")
b["behavior"]["relationships"] = [r for r in b["behavior"]["relationships"] if "::" not in r["to"] + r["from"]]
save("behavior.yml", b)
for p in m["documents"]["requirements"]:   # every requirements file the manifest names
    for f in sorted(glob.glob(os.path.join(d, p))):
        n = os.path.relpath(f, d)
        q = load(n)
        for r in q.get("requirements") or []: r.pop("sourceRefs", None)
        save(n, q)
PY
rm -rf "$out/views"
engview --model "$tmp/engmod.yml" --out-dir "$out/views"
engtrace --model model/engmod.yml --code-root "$root" --out "$out/TRACE-MATRIX.json"
# what the declared tier requires that the model does not meet: must be empty
gap=$(engtrace --model model/engmod.yml --code-root "$root" -tier-gap "$(python3 -c 'import yaml; print(yaml.safe_load(open("model/engmod.yml"))["lifecycle"]["tier"])')")
python3 -c 'import json, sys; g = json.loads(sys.argv[1]); b = g["blocking"] + g["aviationBelowFloor"]; print(json.dumps(g, indent=2)) if b else None; sys.exit(1 if b else 0)' "$gap"
echo "model OK; generated into $out"
