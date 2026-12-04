# V0.7 boundary: semantic endpoint source supplied, not checked

New modules (all uncompiled):

- `ZFCConcrete.lean` constructs the universe from the same closed-shift ZFC model, interprets membership and sethood, constructs tagged Kuratowski pairs and the standard-index powerset cut, and supplies every field of `Presentation`. Internal graph and incidence sets are constructed by pure ZFC Separation, with explicit formulas, not assumed to exist for arbitrary external predicates. Power representation uses the boundedness of an internal subset of the external cut.
- `ZFCConcreteShift.lean` derives a coherent integer action from the same Skolem hull. At type k the encoding is shift by 2k, since j is shift by -2. It supplies the pairing, carrier, sethood and membership laws. Separation in the shifted carrier can be pulled back by applying the inverse automorphism to the representing set, not by assuming the automorphism graph internal.
- `ZFCConcreteTranslation.lean` compiles the entire ambient syntax to pure first-order membership formulas. Original variable names use slots 5i; carrier, sethood and marker parameters use residue classes 1, 2 and 3; scratch variables use residue 4. Recursive term graph tests have local existential scopes. The correctness lemmas are intended to give every instance of the frozen `ShiftData.separation` field. The other fields come from the same shift frame.
- `Solution.lean` now declares the exact frozen `relative_model_consistency : RelativeModelGoal` via `ZFCConcrete.relative_model_consistency_proof`. It has only `HasZFCModel` as premise. The original `topos_from_axioms` target is unchanged.

The mathematical route is now represented at all stages of the semantic model-existence theorem. This is a source-level milestone, not a Lean proof result. No Lean file has been elaborated. The new modules and all dependencies may contain syntax, elaboration, proof, or semantic errors. Source scans and delimiter checks cannot detect those errors.

## Still required

1. Implement a genuine first-order deductive calculus (or translate to a trusted existing first-order logic library), encode both theories in it, show semantic equivalence of the encodings with the frozen specifications, and apply soundness/completeness to derive the exact syntactic consistency implication. It is NOT legitimate to rename `HasZFCModel` as `Con(ZFC)` and report this as an arithmetized theorem. Freeze the syntactic endpoint as a separate independent challenge and extend Comparator accordingly. Binding and alpha-renaming fidelity must be addressed, including the stratified comprehension convention.
2. Provision the pinned Lean and Mathlib environment, compile and repair the entire development. Preserve the six frozen specifications; report any corrections to them separately for approval. The new endpoint has never been accepted by a kernel.
3. Run native trust-zero and all five independent checks and review the seven semantic audits. No audit has been passed or certified.

No new assumed mathematical axiom was added in V0.7. The conditional data structures are used as intermediate proof interfaces, not assumptions in the declared semantic endpoint. Their proposed instances still need actual proof verification.
