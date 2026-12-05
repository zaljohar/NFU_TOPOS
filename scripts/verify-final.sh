#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
logs="${HOLMES_VERIFICATION_LOGS:-verification/current}"
mkdir -p "$logs"

lean --version | tee "$logs/toolchain.log"
sha256sum -c specification/SHA256SUMS | tee "$logs/specification-hash.log"
python3 - <<'PY' | tee "$logs/dependencies.log"
import json
from pathlib import Path
import subprocess

manifest = json.loads(Path("lake-manifest.json").read_text())
toolchain = Path("lean-toolchain").read_text()
for package in manifest["packages"]:
    directory = Path(manifest["packagesDir"]) / package["name"]
    origin = subprocess.check_output(["git", "-C", str(directory), "remote", "get-url", "origin"], text=True).strip()
    head = subprocess.check_output(["git", "-C", str(directory), "rev-parse", "HEAD"], text=True).strip()
    assert head == package["rev"], (package["name"], head, package["rev"])
    assert origin.rstrip("/").removesuffix(".git") == package["url"].rstrip("/").removesuffix(".git")
    print(f"{package['name']} {head} {origin}")
    if package["name"] == "mathlib":
        assert (directory / "lean-toolchain").read_text() == toolchain
PY

lake clean HolmesTopos
lake build Holmes HolmesConsistencyDraft HolmesIntegration 2>&1 | tee "$logs/build.log"
lake env lean Audit.lean > "$logs/baseline-axioms.log" 2>&1
lake env lean DraftAudit.lean > "$logs/draft-axioms.log" 2>&1
lake env lean FinalAudit.lean > "$logs/principal-statements.log" 2>&1
lake env lean --trust=0 HolmesEndpointAudit.lean > "$logs/exact-endpoint-types.log" 2>&1
lake env lean AllAxioms.lean > "$logs/all-axioms.log" 2>&1

export_file=$(mktemp)
trap 'rm -f "$export_file"' EXIT
lake env leanexport MathlibFinal HolmesConsistencyDraft -- \
  Holmes.Syntactic.relative_consistency_ZC_LR \
  Holmes.Syntactic.relative_consistency_ZC_LR_reference \
  Holmes.ArbitraryReference.reference_derives_iff \
  Holmes.ArbitraryReference.reference_models_iff \
  Holmes.ArbitraryReference.target_v1_semantic_adequacy \
  Holmes.Syntactic.reference_model_exists_ZC_LR \
  Holmes.RankData.target_v1_semantic_adequacy \
  Holmes.ReferenceTargetSyntax.target_v1_sentences \
  Holmes.RankData.reference_reconstruction_adequate \
  Holmes.RankData.reference_finite_operations_adequate \
  > "$export_file" 2> "$logs/export-stderr.log"
sha256sum "$export_file" | awk '{print $1}' > "$logs/export-sha256.log"
leanchecker --from-export "$export_file" 2>&1 | tee "$logs/kernel-replay.log"
nanoda_bin verification/nanoda.json < "$export_file" 2>&1 | tee "$logs/nanoda.log"

# Do not treat a successful process exit with reported typechecker errors as a pass.
grep -Fq 'Lean default kernel accepts the solution' "$logs/kernel-replay.log"
grep -Eq 'Checked [0-9]+ declarations with no typechecker errors' "$logs/nanoda.log"
