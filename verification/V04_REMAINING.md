# Version 0.4: precise verification boundary

All six original frozen hashes match. No native or independent kernel run occurred. The static preflight is not evidence of Lean proof validity. The complete endpoint-presence check fails, as intended. The syntactic target remains unfrozen and missing, an explicit audit blocker.

## New source

- `EMTerm.radius`, `eval_agree_inds`, `eval_shift`: finite support of Skolem terms and evaluation locality.
- `Ramsey.window`, `lookup_window`, `window_inc`, `exists_sequence`: index windows and homogeneous sequence extraction.
- `AtomicShift.realize`: finite atomic shift realization without assuming indiscernibility.
- `EMRequirement.combined_finite`, `combined_compactness`: full shift-invariant Skolem structure with arbitrary fixed/unary/binary first-order tests, conditional only on their seed realizability.
- `ZFNatural.omega_exists`, `numeral_injective`, `finite_nonstandard_seed`: construction of omega and finite numeral witnesses from frozen ZFC axioms.
- `ZFNatural.exists_nonstandard_automorphism`: intended model-level theorem with no extra input except HasZFCModel; uses the actual omega and standard numerals of the hull, and a membership-moving automorphism. It is not the rank-spaced theorem, and its source has not been elaborated.

## Open obligations

1. Build and repair all modules, including inherited draft source. Mathlib and the pinned Lean toolchain were unavailable. No declarations above have been confirmed by Lean.
2. Formalize infinite limit ordinals, ordinal addition, the relevant hierarchy construction and definability in the pure first-order language. Instantiate combined_compactness using spaced infinite limit ordinals, with the same nonstandard omega marker. The preliminary membership-chain instance cannot replace this step.
3. Construct the concrete RankCut, Presentation, and ShiftData from that single model. Derive every interface field from ZFC, including the internal least-bound argument and first-order separation for the translated formulas.
4. Finish the frozen RelativeModelGoal and formalize both syntactic theories, completeness and soundness. Freeze the exact syntactic theorem statement before accepting its proof. Do not equate HasZFCModel with syntactic Con(ZFC) by definition.
5. Run the native kernel, Comparator and all five independent/paranoid checker locks, and actually perform seven semantic audits. No such pass is claimed.

No new final endpoint is declared, no unproved custom axiom is added, and no frozen statement is weakened. The lexical check cannot verify logical soundness or even elaboration.
