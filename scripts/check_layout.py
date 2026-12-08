"""Check preserved proof sources and complete coverage by the build entry point."""

from pathlib import Path
import hashlib
import json
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
manifest = json.loads((ROOT / "docs/source-manifest.json").read_text())
errors = []
for relative, record in manifest["files"].items():
    source = ROOT / "Proofs" / relative
    if not source.is_file():
        errors.append(f"Missing original source: {relative}")
    elif hashlib.sha256(source.read_bytes()).hexdigest() != record["sha256"]:
        errors.append(f"Original source changed: {relative}")

modules = {}
paths = list((ROOT / "Proofs").rglob("*.lean"))
paths += list((ROOT / "Paper").rglob("*.lean"))
paths += [ROOT / "MainResults.lean", ROOT / "Publication.lean"]
for path in paths:
    base = ROOT / "Proofs" if path.is_relative_to(ROOT / "Proofs") else ROOT
    name = ".".join(path.relative_to(base).with_suffix("").parts)
    if name in modules:
        errors.append(f"Duplicate module: {name}")
    modules[name] = path

reachable = set()
pending = ["Publication"]
while pending:
    name = pending.pop()
    if name in reachable or name not in modules:
        continue
    reachable.add(name)
    for line in modules[name].read_text().splitlines():
        match = re.match(r"\s*(?:public\s+)?import\s+([^/]+)", line)
        if match:
            pending.extend(match.group(1).split())
for name in sorted(set(modules) - reachable):
    errors.append(f"Module omitted from full build: {name}")

if errors:
    print("\n".join(errors), file=sys.stderr)
    sys.exit(1)
print(f"Preserved {len(manifest['files'])} original sources byte for byte.")
print(f"All {len(modules)} local Lean modules are covered by Publication.lean.")
