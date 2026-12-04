#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
log=verification/combined/logs
mkdir -p "$log"

python3 scripts/check-source.py
python3 scripts/make-unified.py --check
sha256sum -c verification/combined/fixtures.sha256
lean --version | tee "$log/lean-version.txt"
lake build Combined UnifiedProof CombinedChallenge 2>&1 | tee "$log/build.txt"
lake env lean --trust=0 UnifiedProof.lean 2>&1 | tee "$log/trust-zero.txt"
lake env lean --trust=0 verification/combined/AxiomReport.lean 2>&1 | tee "$log/endpoint-axioms.txt"
lake comparator --config comparator-combined.json --paranoid 2>&1 | tee "$log/comparator.txt"
