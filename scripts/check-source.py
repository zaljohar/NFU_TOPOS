#!/usr/bin/env python3
"""Static preflight only; not a proof checker or semantic audit."""
from pathlib import Path
import hashlib, json, re, sys, tomllib
root = Path(__file__).resolve().parents[1]
manifest = json.loads((root/'verification/holmes-frozen.json').read_text())
for name, digest in manifest.items():
    actual = hashlib.sha256((root/name).read_bytes()).hexdigest()
    if actual != digest:
        sys.exit(f'FROZEN SPECIFICATION MISMATCH: {name}')
print(f'Frozen source hashes match ({len(manifest)} files).')
active = sorted((root/'Holmes').rglob('*.lean')) + sorted((root/'integration').rglob('*.lean')) + [root/n for n in ('Holmes.lean', 'HolmesConsistencyDraft.lean', 'Audit.lean', 'DraftAudit.lean', 'FinalAudit.lean', 'AllAxioms.lean', 'HolmesEndpointAudit.lean')]
for p in active:
    # Simple lexical check: remove nested Lean block comments and line comments.
    s = p.read_text(); out = []; i = 0; depth = 0
    while i < len(s):
        if s.startswith('/-', i): depth += 1; i += 2; continue
        if depth:
            if s.startswith('-/', i): depth -= 1; i += 2
            else: i += 1
            continue
        if s.startswith('--', i):
            j = s.find('\n', i); i = len(s) if j == -1 else j; continue
        out.append(s[i]); i += 1
    if depth: sys.exit(f'Unclosed comment: {p.name}')
    s = ''.join(out)
    if re.search(r'\b(sorry|admit|sorryAx|unsafe)\b', s) or re.search(r'^\s*(?:(?:private|protected|public)\s+)?axiom\s+', s, re.M):
        sys.exit(f'Forbidden proof token in {p.name}')
    if re.search(r'^\s*(?:public\s+)?import\s+(?:Challenge|Solution|NFUTopos)(?:\.|\b)', s, re.M):
        sys.exit(f'Legacy/fixture import in Holmes source: {p.name}')
print(f'Static Holmes source placeholder/import scan: PASS ({len(active)} files; legacy NFUTopos excluded).')
json.loads((root/'verification/nanoda.json').read_text())
tomllib.loads((root/'lakefile.toml').read_text())
print('JSON/TOML parse: PASS. No Lean or semantic claim follows.')
