#!/usr/bin/env bash
# Local Lean build and axiom audit. This is NOT the five-lock certification.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p verification
if ! command -v lake >/dev/null || ! command -v lean >/dev/null; then
  printf '%s\n' 'BLOCKED: Lean/Lake not installed.' | tee verification/status.log
  exit 2
fi
lean --version | tee verification/toolchain.log
if grep -REn '\b(sorry|admit|sorryAx)\b|^[[:space:]]*axiom[[:space:]]' Holmes.lean Holmes Audit.lean; then
  echo 'FAIL: placeholder or explicit axiom detected.' | tee verification/status.log
  exit 1
fi
lake build 2>&1 | tee verification/build.log
lake env lean Audit.lean 2>&1 | tee verification/axioms.log
if grep -q 'sorryAx' verification/axioms.log; then
  echo 'FAIL: sorryAx detected.' | tee verification/status.log
  exit 1
fi
printf '%s\n' 'Local build and axiom audit completed; semantic and independent checks not certified.' | tee verification/status.log
