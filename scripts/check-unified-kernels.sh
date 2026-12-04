#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
log=verification/combined/logs
mkdir -p "$log"
export_file=$(mktemp)
trap 'rm -f "$export_file"' EXIT
mapfile -t targets < <(python3 -c 'import json; print(*json.load(open("comparator-combined.json"))["theorem_names"], sep="\n")')
lake env leanexport UnifiedProof -- Quot Quot.mk Quot.lift Quot.ind "${targets[@]}" \
  propext Classical.choice Quot.sound Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod \
  Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat \
  List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam > "$export_file"
test -s "$export_file"
sha256sum < "$export_file" > "$log/unified-export.sha256"
lake env leanchecker-paranoid --from-export "$export_file" > "$log/unified-leanchecker-paranoid.txt" 2>&1
lake env lean4lean --import "$export_file" > "$log/unified-lean4lean.txt" 2>&1
grep -Eq '^checked [1-9][0-9]* declarations' "$log/unified-lean4lean.txt"
lake env nanoda_bin verification/combined/nanoda.json < "$export_file" > "$log/unified-nanoda.txt" 2>&1
grep -Fq 'with no typechecker errors' "$log/unified-nanoda.txt"
lake env con-leche --verified --jobs=2 "$export_file" > "$log/unified-con-leche.txt" 2>&1
grep -Eq 'con-leche: accepted .+\(--verified\)' "$log/unified-con-leche.txt"
lake env con-ron --verified --jobs=2 "$export_file" > "$log/unified-con-ron.txt" 2>&1
grep -Eq 'con-ron: accepted .+\(--verified\)' "$log/unified-con-ron.txt"
