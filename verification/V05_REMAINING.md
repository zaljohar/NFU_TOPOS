# V0.5 exact boundaries

No new frozen axiom or goal, no additional assumed mathematical axiom, and no new library dependency. The original V0.4 archive is the base. All newly written Lean source is unelaborated.

New intended intermediate theorems:
- `ZFOrdinal.compare`, `ZFOrdinal.member_numeral`
- `ZFNatural.formula_induction`, `omega_ordinal`, `omega_zero_or_succ`, `nonstandard_above`, `formula_overspill`
- `ZFDefinableCut.stage_overspill`, `toRankCut`
- `ZFOrdinal.exists_infinite_ordinal_shift`

Outstanding:
1. Full limit-ordinal spacing, not merely every standard finite gap. The latter is insufficient to establish the original rank construction.
2. Internal recursion / rank hierarchy in the same ZFC model, all required definability and rank closure lemmas, and actual Presentation and ShiftData instances. The definable-cut construction still takes an actual stage formula and monotonicity proof as inputs.
3. Full semantic model-existence endpoint `relative_model_consistency`.
4. Exact syntactic first-order proof calculus, correspondence and completeness/soundness; freeze and prove `relative_syntactic_consistency`.
5. Actual native Lean build, Comparator and five checkers, seven audits. No toolchain available; DNS to GitHub failed again. Static scans are not proof verification. Expect elaboration errors to be discovered and repaired when Lean is available.
