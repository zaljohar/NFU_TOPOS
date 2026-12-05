#!/usr/bin/env python3
"""Static Holmes endpoint preflight; actual types are checked by Lean."""
from pathlib import Path
import re
r = Path(__file__).resolve().parents[1]
for name in ('relative_consistency_ZC_LR', 'relative_consistency_ZC_LR_reference'):
    assert re.search(r'\btheorem\s+' + name + r'\b', (r/'integration/MathlibFinal.lean').read_text()), name
    assert 'Holmes.Syntactic.' + name in (r/'HolmesEndpointAudit.lean').read_text(), name
print('Holmes endpoint names present; actual types require Lean.')
