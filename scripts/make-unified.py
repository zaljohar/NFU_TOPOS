#!/usr/bin/env python3
"""Flatten the Combined import graph into one independently checkable Lean file."""
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parents[1]
seen = set()
external = []
parts = []

def visit(module):
    if module in seen:
        return
    seen.add(module)
    source = root.joinpath(*module.split(".")).with_suffix(".lean")
    if not source.is_file():
        external.append(module)
        return
    body = source.read_text()
    for dep in re.findall(r"^import (\S+)\s*$", body, re.MULTILINE):
        visit(dep)
    body = re.sub(r"^import \S+[^\S\n]*\n", "", body, flags=re.MULTILINE)
    parts.append(f"section\n\n/- {source.relative_to(root)} -/\n{body.strip()}\n\nend\n")

visit("Combined")
output = "\n".join(f"import {dep}" for dep in external) + "\n\n" + "\n".join(parts)
target = root / "UnifiedProof.lean"
if sys.argv[1:] == ["--check"]:
    if target.read_text() != output:
        sys.exit("UnifiedProof.lean is out of sync. Run scripts/make-unified.py.")
else:
    target.write_text(output)
