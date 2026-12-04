# NFU F-Topos — v0.8 verification repair

This repository is a Lean formalization of the relative consistency of the revised local-F NFU theory, with primitive type-level pairs, empty pairing, F1–F4, LF and PR. The original NFU comprehension language excludes F. No unrestricted fixed-type F-separation schema is assumed.

## Exact goals

`Solution.lean` now contains source declarations of all three frozen goals:

* `NFUTopos.relative_model_consistency : RelativeModelGoal`
* `NFUTopos.topos_from_axioms : ToposFromAxiomsGoal`
* `NFUTopos.relative_syntactic_consistency : RelativeSyntacticGoal`

The last goal is `Deductive.ConZFC → Deductive.ConTarget`, where `Con` means no finite signed-tableau refutation from the indicated theory. It is NOT defined as satisfiability. The new frozen specification `NFUTopos/DeductiveSpec.lean` encodes the full recursive syntax, finite proof rules, source theory and target theory. `NFUTopos/ZFCFormulaSpec.lean` contains the unchanged ZFC formula templates moved out of `ZFCEncoding.lean`. All target schema instances have finite stratification certificates; the proposed proof of `finite_certificate` relates these to the original stratification predicate. The tableau calculus admits fresh parameter constants and has soundness and Henkin completeness proof source for universally closed parameter-free theories. This is an external syntactic consistency theorem, not an arithmetization inside PA or ZFC.

## What is new

* `DeductiveSyntax.lean`: capture-safe substitution, bounded support, classical connectives and universal closure.
* `Tableau.lean`: soundness for equality, logical connectives, quantifiers, cut and naming arbitrary terms.
* `DeductiveEncoding.lean`: semantic correspondence for source and target axioms, finite type certificate argument, soundness consequences.
* `HenkinSaturation.lean`: finite-extension consistency, decisions, witnesses, term names, enumeration and consistency of the union.
* `HenkinGround.lean`: capture-safe grounding and its interaction with instantiation and universal closure.
* `HenkinTruth.lean`: quotient model on parameter names, equality and predicate congruence, truth lemma, completeness and both theory-specific bridges.
* `SyntacticGoals.lean`: the exact new statement fixture, separate from the proofs.

All earlier semantic specification files are byte-identical to v0.7. The old challenge and comparator files are archived under `verification/v07-fixtures/` with their original hash manifest. The current challenge and comparator were extended to include the third theorem. The v0.8 manifest contains ten files. Several earlier proof modules received explicit `include h in` annotations for hypotheses used only in proof bodies. The generated comprehension source and its generator were updated together. These changes are not changes to any mathematical axiom or theorem target.

## Verification

All three challenge endpoints build on Lean 4.36.0 and pass native trust-zero checks. Comparator accepted all three with the permitted axioms `propext`, `Classical.choice` and `Quot.sound`. Each of the five paranoid checkers accepted the solution. The seven semantic audits are recorded in `verification/SEMANTIC_REVIEW.md`.

The original frozen `DeductiveSpec.lean` and its manifest are archived under `verification/v08-fixtures/`. Two qualified references to the same `Context.fresh` predicate correct elaboration in the two eigenparameter rules. The three challenge declarations and their goal aliases are byte-identical to the upload.

Run with the pinned toolchain and the committed Lake manifest.

```sh
lake exe cache get Mathlib.Order.Filter.Ultrafilter.Defs Mathlib.Order.Filter.AtTopBot.Finset Mathlib.Tactic.Tauto Mathlib.Tactic.DeriveEncodable
bash scripts/five-lock.sh
```

The Cloud host blocked Comparator's Bubblewrap UID mapping. The standard driver log records this failure. The successful Comparator run used `--paranoid --inadvisably-no-sandbox` inside the existing workspace sandbox. See `verification/FIVE_LOCKS.md` and `verification/logs/` for the two runs. Versioned notes and logs marked v0.8 or earlier record the uploaded draft's historical status.
