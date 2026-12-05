#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
sha256sum -c specification/SHA256SUMS
lake build Holmes
lake build HolmesConsistencyDraft
lake env lean DraftAudit.lean
# This script is a build/axiom check, not a statement-equivalence certificate.
# It does not prove syntactic relative consistency or run all five locks.
