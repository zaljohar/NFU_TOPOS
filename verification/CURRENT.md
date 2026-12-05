# Current verification of the ZC + LR endpoint

## Principal theorem

```lean
Holmes.Syntactic.relative_consistency_ZC_LR :
  Holmes.Syntactic.Con Holmes.Syntactic.SourceTheory →
  Holmes.Syntactic.Con Holmes.ReferenceTargetSyntax.TargetV1Candidate
```

`Con T` is definitionally `¬ Derives T NFUFormula.bot`. The theorem has a
single substantive premise. The source is `PureZCLR`, the relational
elimination of the definitional Kuratowski syntax for `ZCLRAxiom`.
The filter used internally is constructed by the pinned Mathlib adapter.
The exact Lean statements and dependencies are in
`current/principal-statements.log`.

## Five locks

| Lock | Result and scope |
|---|---|
| Frozen specification integrity | Pass. The original TARGET-v1.md digest is unchanged and the script checks the supplied manifest. |
| Complete Lean kernel compilation | Pass for the entire project, including every integration module and the two audit programs. See the build and audit logs. |
| Axiom dependencies | Pass. The per-declaration audit permits only propext, Classical.choice and Quot.sound. No extra set-theoretic or consistency assumptions enter as Lean axioms. |
| Independent kernel replay | Pass for the endpoint, model-existence theorem, and reference comparison theorems and their transitive proof dependencies. The fresh Lean kernel and Nanoda consume the same export. Nanoda reports an axiom pretty-print diagnostic with zero typechecking errors. |
| Independent statement equivalence and adequacy | Pass for the stated reading of the frozen clauses. Lean checks the semantic comparison over arbitrary nonempty membership structures and proves deductive equivalence to the separate closed reference theory. |

### Scope of the reference comparison

`target_v1_semantic_adequacy` is a bidirectional satisfaction theorem for
the whole candidate on `RankData.Ambient`. It uses the named universal
properties on all ambient object and clean arrow codes. The ambient
semantic reference, exact recovery relation, and finite-operations
reference are expressed separately from the first-order sentence family.
`reference_finite_operations_adequate` identifies the finite-operations
formula with an independently phrased membership-only reference for empty
set, unordered pairing, union, powerset, product and function space.
Function-space members must have only source Kuratowski pairs, totality
and uniqueness. `reference_model_exists_ZC_LR` supplies a model of these
semantic clauses under the same single syntactic premise.

The new `Holmes.ArbitraryReference.target_v1_semantic_adequacy` removes
the Boffa-carrier restriction. It interprets pairing relationally by
actual members and sethood. It uses arbitrary membership and sethood
relations, without a rank, automorphism or assumed set-theoretic
operations. The semantic reference covers the ambient axioms and every
reconstruction clause. `ReferenceTheory` consists of the closed
first-order sentences valid in the separately stated semantic reference.
It is a theory given by semantic validity. No separate effective axiom
enumeration is asserted.

`reference_derives_iff` establishes both directions of deductive
equivalence in the same Hilbert calculus for every formula, including
open formulas. The nontrivial direction uses completeness for the
candidate extended by the negation of a closed reference sentence.
`reference_models_iff` gives the corresponding equivalence on arbitrary
carriers in every Lean universe. The resulting
`relative_consistency_ZC_LR_reference` uses exactly the original
syntactic consistency premise to derive syntactic consistency of the
separate reference theory.

The frozen prose does not enumerate the finite operations or specify
exact presentations of Infinity and Choice. The proved reference uses
the six previously documented operations, Dedekind Infinity, and
transversals of disjoint nonempty families. The original frozen text is
preserved byte for byte.

## Seven semantic audits

1. **Source strength.** The final source family includes extensionality,
   empty set, pairing, union, powerset, Infinity, Foundation, well-ordering,
   Separation and the finite LR instances. The general Rank declaration
   belongs to an earlier family and has no constructor in `ZCLRAxiom`.
   The source proof extracts represented histories and uses Foundation
   on separated sets of bad indices. Replacement is absent. The
   cofinal ultrafilter is metatheoretic and comes from Lean's classical
   foundations through Mathlib.
2. **Syntax and completeness.** The Hilbert rules have a proved
   valuation soundness theorem. Renaming and universally closing the
   source do not require a new consistency premise. The Henkin proof
   protects witness parameters from unrestricted generalization, preserves
   consistency through finite proof support, saturates the union of the
   stages, and constructs the truth-lemma quotient on named constants.
   `Protected.complete` connects the exact Con predicate to a model.
3. **Model and automorphism.** The source compiler eliminates actual
   Kuratowski terms into equality and membership, and extracts the
   set-theoretic structure from a pure model. The LR scheme yields a
   metatheoretic increasing sequence by choosing least definable chain
   endpoints. Simultaneous Ramsey homogeneity gives finite diagram
   satisfiability. The cofinal-filter term quotient and the truth lemma
   transfer source laws. The integer shift moves the rank down and
   preserves membership. The named term hull is surjective onto the
   term quotient.
4. **Stratified comprehension.** The candidate scheme uses lexical
   stratification. A shadowing binder may assign its own type, and the
   translation adjusts both the type valuation and the object valuation.
   Comprehension quantifies parameters and the kernel verifies closure
   of all target axioms.
5. **Holmes reconstruction and large sets.** The graph is a clean
   injection from the singleton collection into all sets, with the original
   direct-image law. One witness recovers membership and defines the range
   category. Ambient pairs are Kuratowski pairs. Codes for O, Sall and V
   have the required membership extensions, self-membership and subset
   saturation. The union of O is V and V lies outside the object collection.
6. **ETCS.** The transport quantifies over all ambient clean graph codes
   and uses equality of entire codes. It covers initial and terminal objects,
   binary products, equalizers, exponential evaluation with arbitrary test
   product cones, the truth-classifier pullback, terminal generator,
   nondegeneracy, NNO recursion, and epi splitting. The reconstructed
   finite operations are compared separately from ambient union closure.
7. **Endpoint and target adequacy.** Syntactic soundness transfers the
   model to nonderivability of contradiction. The fixed English
   specification matches the covered assertions on the constructed
   carrier subject to the explicit wording choices above. The arbitrary-model semantic comparison and deductive-equivalence certificate are now checked.

## Changes made

- Pinned a Lean 4.36.0-compatible Mathlib revision and included all final
  and historical integration modules in the default build.
- Repaired elaboration across the source compiler, proof calculus, Henkin
  construction, quotient truth lemma, rank-history arguments and target
  transport. The repairs make section dependencies explicit, preserve
  capture-avoiding substitutions, and align exact relation witnesses and
  binder valuations with their statements.
- Added two-way semantic comparison of the ambient axioms and reconstruction
  sentence, a separate finite-operations reference, sentence closure,
  and access to the resulting reference model from syntactic consistency.
- Added full-project axiom auditing and reproducible endpoint replay.
  The target text, original Endomorphism law, Kuratowski pairing, source
  axiom family and principal theorem statement are preserved.

### Proof repairs by stage

- **Logic and completeness.** Used the core classical contradiction rule and
  corrected explicit binder introductions and capture-avoiding valuation
  rewrites. Fixed the identity proof in the deduction theorem, finite axiom
  support and monotonicity of Henkin stages. Made quotient motives and their
  setoids explicit. Bound odd witness names are protected from generalization.
- **Source and model.** Fixed type bounds in the relational Kuratowski
  compiler and proved the pairing compatibility needed by Separation
  transfer. The least-rank seed proof now transports its equality at the
  source rank code explicitly. Repaired the term-quotient existential
  step, in which the same Skolem term supplies a witness at every
  coordinate satisfying the request. Recovered operations are transferred
  through the truth lemma, with Separation tested on an actual formula.
- **Target.** Fresh-binder proofs now rewrite valuation updates by separate
  same-index and distinct-index lemmas. This keeps freshness explicit
  in composition, arbitrary products, classification and finite operations.
  The finite product result uses the exact membership specification of the
  recovered product. The all-codes recovery comparison checks sethood and
  both directions of the pair-membership condition.
