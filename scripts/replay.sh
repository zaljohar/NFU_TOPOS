#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p verification
export_file=$(mktemp)
trap 'rm -f "$export_file"' EXIT
mapfile -t declarations < <(awk '/^#print axioms / {print $3}' Audit.lean)
lake env leanexport Holmes -- "${declarations[@]}" > "$export_file"
{
  printf 'Export lines: '
  wc -l < "$export_file"
  printf 'Export SHA-256: '
  sha256sum "$export_file" | cut -d ' ' -f 1
} | tee verification/export.log
leanchecker --from-export "$export_file" 2>&1 | tee verification/kernel-replay.log
nanoda_bin verification/nanoda.json < "$export_file" 2>&1 | tee verification/nanoda.log
