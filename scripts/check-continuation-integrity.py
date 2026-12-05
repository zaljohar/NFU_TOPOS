#!/usr/bin/env python3
"""Non-kernel source checks only; not proof verification."""
from pathlib import Path
import hashlib, re, sys, zipfile
root = Path(__file__).resolve().parents[1]
new = ('SourceAdequacy', 'PureSource', 'ReferenceTargetSyntax', 'SyntacticConsistency', 'ReferenceAtomicAdequacy')
for name in new:
    p = root/'Holmes'/(name+'.lean')
    # Conservative textual check, not an axiom-dependency analysis.
    text = p.read_text()
    if re.search(r'(?m)^\s*axiom\s|\b(?:sorry|admit|sorryAx)\b', text):
        raise SystemExit('Unexpected placeholder or explicit axiom token: '+str(p))
    print(name, len(text.splitlines()), 'lines; no explicit placeholder or axiom token')
if len(sys.argv) > 1:
    with zipfile.ZipFile(sys.argv[1]) as z:
        for name in z.namelist():
            if name.startswith('Holmes/') and name.endswith('.lean'):
                assert (root/name).read_bytes() == z.read(name), name
        for name in ('specification/TARGET-v1.md','specification/SHA256SUMS'):
            assert (root/name).read_bytes() == z.read(name), name
    print('All previous Holmes modules and frozen target are byte-for-byte unchanged.')
print('No kernel checks performed.')
