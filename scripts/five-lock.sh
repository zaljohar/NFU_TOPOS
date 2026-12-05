#!/usr/bin/env bash
# Holmes driver. The older NFUTopos Comparator is a different development.
set -euo pipefail
cd "$(dirname "$0")/.."
python3 scripts/check-source.py
python3 scripts/check-endpoints.py
if ! command -v lean >/dev/null || ! command -v lake >/dev/null; then
  echo 'BLOCKED: Lean and Lake are not installed. No fresh kernel checks performed.' >&2
  exit 2
fi
if command -v elan >/dev/null; then
  lean_bin="$(dirname "$(elan which lean)")"
else
  lean_bin="$(lean --print-prefix)/bin"
fi
export PATH="$lean_bin:$PATH"
for checker in leanexport leanchecker nanoda_bin; do
  if ! command -v "$checker" >/dev/null; then
    echo "BLOCKED: missing $checker" >&2
    exit 2
  fi
done
# Never overwrite the archived evidence from the successful Holmes run.
export HOLMES_VERIFICATION_LOGS="${HOLMES_VERIFICATION_LOGS:-verification/ci-holmes}"
bash scripts/verify-final.sh
# The static check also ensures Lake has not silently changed the frozen pins.
python3 scripts/check-source.py
printf '%s\n' 'Holmes build, axiom audit, endpoint checks and Lean/Nanoda replay completed.' \
  'No claim of a five-backend Comparator run or fresh human semantic certification.'
