#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
python3 scripts/check-source.py
mkdir -p verification/logs
if ! command -v lean >/dev/null || ! command -v lake >/dev/null; then
  echo 'BLOCKED: Lean and Lake are not installed. NO LOCKS PASSED.' >&2
  exit 2
fi
lean --version | tee verification/logs/lean-version.txt
lake --version | tee verification/logs/lake-version.txt
# This is only the build of the development, not a pass of the endpoint.
lake build NFUTopos Solution 2>&1 | tee verification/logs/build.txt
lake env lean --trust=0 NFUTopos.lean 2>&1 | tee verification/logs/trust-zero.txt
lake env lean --trust=0 Solution.lean 2>&1 | tee verification/logs/solution-trust-zero.txt
# Fail closed unless all final statements, including the syntactic bridge, exist.
python3 scripts/check-endpoints.py
# Comparator's paranoid mode uses the default kernel and the five bundled
# independent/paranoid checkers: exact statements and allowed axioms included.
lake comparator --paranoid 2>&1 | tee verification/logs/comparator.txt
# Semantic audits are deliberately separate and cannot be inferred from this log.
echo 'Comparator completed; review all checker logs and separately approve S1–S7.'
