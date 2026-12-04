# V0.3 verification boundary

All previous frozen hashes are unchanged. No Lean module in this development has yet been elaborated in the delivery environment. New files are draft proof source, not established kernel results.

## New proof-source layers

1. Pure ZF formula valuation and renaming (`ZFLogic`).
2. Skolem term hull and elementarity; well-defined shifts and two-sided inverse from shift-invariance (`SkolemHull`).
3. Exact first-order ZFC formula encoding, including all Separation/Replacement instances, and transfer to the hull (`ZFCEncoding`).
4. Finite-arity binary infinite Ramsey and simultaneous refinement (`Ramsey`).
5. Ultrafilter quotient and Los transfer of all pure ZF formulas (`UltraCore`).
6. Specialized Skolem-structure compactness from finite realizability, using a cofinal ultrafilter on finite requirement sets (`EMCompactness`). The ultrafilter is constructed using Mathlib's ordinary ultrafilter lemma, not a custom assumed axiom. The dependency is declared at release v4.36.0 but has not been downloaded or resolved to a Lake manifest.

## Remaining work

- Elaborate and repair all modules against the pinned toolchain. Do not infer correctness from absence of forbidden tokens.
- Prove finite-support bounds for Skolem terms and formalize the simultaneous Ramsey finite-satisfaction argument for the combined shift constraints, nonstandard c, and ordinal-spacing requirements. Encode internal omega, standard numerals, ordinals, ordinal addition and ranks, and prove their needed existence and definability from ZFC (not external well-foundedness).
- Apply `em_compactness` to the actual full requirements and use the hull and automorphism proofs. Prove that the resulting model has the required rank-shifting automorphism and nonstandard natural.
- Build the concrete `RankCut`, `Presentation`, and `ShiftData` instances from that same model. In particular, establish pure-language definability of the translated formulas and the internal least-bound instance, then derive all representation, rank and closure fields from ZFC.
- Finish the model-existence endpoint and the separate formal syntactic proof-calculus soundness/completeness bridge. Freeze the exact syntactic endpoint before accepting any solution. `HasZFCModel` is not a definition of syntactic `Con(ZFC)`.
- Run native Lean, the actual five-lock tools, and the seven independent semantic audits. Comparator and the independent proof checkers have not been provisioned here; the runner is not a substitute for those tools.

## Verification status

The six original hashes and the lexical source preflight are checked. The endpoint check is intentionally failing. No kernel, independent lock, or semantic audit has passed. No theorem has been added to Solution.lean to assert the missing endpoints. There is no weakened theorem accepted as a replacement for the requested result.
