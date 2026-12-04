# NFU F Topos and ETCS Combined Proof

`UnifiedProof.lean` contains both developments in one Lean document. It imports Lean and selected Mathlib modules. `Combined.lean` is the equivalent entry point for the modular sources.

The combined theorem `NFUTopos.relative_etcs_consistency` proves that tableau consistency of ZFC implies tableau consistency of the frozen NFU+F target and gives one model of that target whose coded category is an elementary topos with a natural numbers object, Boolean subobjects, well-pointedness, and categorical splitting Choice.

- `relative_etcs_model` gives the same model starting from a ZFC model.
- `etcs_from_axioms` retains the general criterion. In any model of the frozen NFU+F axioms, the four additional properties hold together exactly when ambient splitting Choice holds.
- `etcs_schema_coverage` establishes reverse coverage of the typed vocabulary for every frozen stratified formula. The forward translation, including parameters, supplies the ETCS comprehension instances from the frozen NFU schema.

The syntactic conclusion uses the original finite signed-tableau calculus and the original encoded NFU+F theory. The four ETCS properties are proved semantically in the same witness. The formal result makes no separate claim about a new arithmetization or a separately encoded ETCS theory.

## Reproduce the checks

Use Lean 4.36.0 and the included pinned Mathlib manifest.

```sh
lake exe cache get Mathlib.Order.Filter.Ultrafilter.Defs Mathlib.Order.Filter.AtTopBot.Finset Mathlib.Tactic.Tauto Mathlib.Tactic.DeriveEncodable Mathlib.Data.Nat.Pairing
bash scripts/verify-combined.sh
bash scripts/check-unified-kernels.sh
```

After changing the modular sources, run `python3 scripts/make-unified.py` to regenerate the single file. The verification driver checks that the committed single file is in sync before compiling it. Audit and checker evidence is under `verification/combined/`. The inherited V0.8 logs and challenge are retained as the baseline.
