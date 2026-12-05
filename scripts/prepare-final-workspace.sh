#!/usr/bin/env bash
# Copy to a separate Mathlib-enabled workspace. The original dependency-light
# repository and its historical lock data are not modified.
set -euo pipefail
if [[ $# -ne 2 ]]; then
  echo "Usage: $0 VERIFIED_COMPATIBLE_MATHLIB_GIT_REV NEW_WORKSPACE" >&2
  exit 2
fi
rev=$1
out=$2
if [[ ! "$rev" =~ ^[a-zA-Z0-9._/-]+$ ]]; then
  echo 'Invalid revision string.' >&2; exit 2
fi
if [[ -e "$out" ]]; then
  echo 'Choose a new workspace; refusing to overwrite.' >&2; exit 2
fi
root=$(cd "$(dirname "$0")/.." && pwd)
out=$(realpath -m "$out")
case "$out/" in "$root/"*) echo "Choose a workspace outside the original repository." >&2; exit 2;; esac
mkdir -p "$out"
# Avoid copying local build caches or nested workspaces.
(cd "$root" && tar --exclude='./.lake' --exclude='./.git' -cf - .) | (cd "$out" && tar -xf -)
cd "$out"
cat >> lakefile.toml <<TOML

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "$rev"

[[lean_lib]]
name = "MathlibFilterV2"
srcDir = "integration"

[[lean_lib]]
name = "MathlibFinal"
srcDir = "integration"
TOML
printf '%s\n' 'Prepared workspace. Check the chosen Mathlib revision uses a compatible Lean toolchain.'
printf '%s\n' 'Then run: lake update; lake build HolmesConsistencyDraft MathlibFinal; lake env lean DraftAudit.lean'
