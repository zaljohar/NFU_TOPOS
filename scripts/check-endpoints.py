#!/usr/bin/env python3
"""Do not allow a conditional model lemma to count as the final theorem."""
from pathlib import Path
import re, json, sys
r=Path(__file__).resolve().parents[1]
s=(r/'Solution.lean').read_text()
required=['relative_model_consistency','topos_from_axioms','relative_syntactic_consistency']
missing=[n for n in required if not re.search(r'\btheorem\s+'+n+r'\b',s)]
cfg=json.loads((r/'comparator.json').read_text())
missing_targets=[n for n in required if 'NFUTopos.'+n not in cfg['theorem_names']]
if missing or missing_targets:
    print('BLOCKED: missing final proof declarations:', ', '.join(missing), file=sys.stderr)
    print('BLOCKED: missing frozen Comparator targets:', ', '.join(missing_targets), file=sys.stderr)
    sys.exit(3)
print('Endpoint names present; this is not a proof check.')
