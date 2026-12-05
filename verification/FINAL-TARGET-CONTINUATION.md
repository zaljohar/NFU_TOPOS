# ZC + LR: end-to-end reference-target draft

## Status and scope

This checkpoint continues `Holmes_Topos_ZC_LR_Protected_Henkin_UNVERIFIED.zip`.
It adds proof bodies for the remaining reference-target satisfaction steps,
including the previously omitted reconstructed finite operations, and an
end-to-end theorem body with syntactic source consistency as its only premise.
**No new proof body has been elaborated or kernel-checked in this environment.**
The baseline logs are historical. There may be compilation failures or substantive
proof repairs. Do not report a verified consistency theorem or a successful
five-lock or seven-semantic-audit result on the basis of this archive.

The original `Holmes/*.lean` modules and `specification/TARGET-v1.md` are preserved
byte-for-byte. The new candidate strengthens the former reference encoding rather
than silently changing its meaning. No Replacement or general Rank axiom is added
to the source. The proof does not change the original Kuratowski pairing,
Endomorphism axiom, or ordinary graph codes of the model.

## Main endpoint

`Holmes.Syntactic.relative_consistency_ZC_LR` (in `integration/MathlibFinal.lean`):

```lean
theorem relative_consistency_ZC_LR : Con SourceTheory → Con TargetV1Candidate := by
  intro hc
  exact relative_consistency_ZC_LR_with_filter hc
    (FinalFilter.truthFilter (Demand SkolemSymbol)) (FinalFilter.tail_large (Demand SkolemSymbol))
```

Here `SourceTheory` is the existing pure relational `PureZCLR` family;
`Con` is the existing syntactic nonderivability predicate. `TargetV1Candidate`
is the new explicitly encoded first-order family, with full lexical
stratified comprehension and one common Endomorphism witness in the
reconstruction/ETCS/large-set/finite-operation sentence. The name *Candidate*
is deliberate: an independent statement-equivalence review against the frozen
English specification is still needed. The final theorem body uses no explicit
source-model, Henkin, indiscernibility, rank, filter, or target-satisfaction
premise. The filter existence is supplied by the Mathlib adapter using the
metatheoretic ultrafilter lemma, not by a new internal axiom of ZC + LR.

The dependency-light intermediate endpoint
`relative_consistency_ZC_LR_with_filter` retains an explicit cofinal truth-filter
input. The new `RelativeConsistencyV1Candidate` is a proposition definition for
reference/comparator use. The earlier `RequestedRelativeConsistency` remains
unchanged, referring to the older candidate.

## New modules and proof organization

1. `ReferenceRelations.lean`: ambient object, function, composition,
   commutativity and identity predicates, logical decoding, and the bijective
   representation of actual object and clean graph codes by `RankObj` and
   `BHom`. General quantified-object/arrow transport lemmas are provided.
2. `ReferenceCategoryPredicates.lean`: explicit ambient-code reading of the
   18 first-order categorical predicates. These are definitions and proposed
   syntax-evaluation equivalences, not assumed categorical axioms.
3. `ReferenceCategoryTransfer.lean`: proof bodies transporting identity and
   composition, initial and terminal objects, products and equalizers,
   exponential evaluation/transpose, classifier, generator, nondegeneracy,
   recursion and epi splitting from the existing `SatisfiesETCS`. Surjectivity
   over all ambient codes is used for every universal property. Product cones,
   transposes, monomorphisms, epimorphisms and truth pullbacks are compared in
   both directions. Arbitrary test products in the exponential are handled
   by the pre-existing `exponential_arbitrary_product` draft, not by limiting
   the reference to a selected canonical product.
4. `ReferenceReconstructionTransfer.lean`: actual Endomorphism formula,
   exact recovery graph, actual O, Sall and V, subset saturation and failure of
   ambient union closure. All clauses use the same S. The original candidate
   reconstruction sentence now has an assembly proof body.
5. `RecoveredFiniteOperations.lean`: independent pure membership-definitional
   syntax for the reconstructed operations, evaluation lemmas and explicit
   closure witnesses. See the interpretation below.
6. `ExactTargetV1.lean`: strengthened candidate syntax, satisfaction of the
   complete candidate, soundness, and assembly starting from source `Con`.
7. `integration/MathlibFilterV2.lean`, `integration/MathlibFinal.lean`:
   the small external-filter adapter and final endpoint. The first is a revised
   adapter, preserving the previous optional adapter as history.

## Precise reading of the finite-operations clause

TARGET-v1 states that reconstructed finite operations on objects are a separate
assertion but does not list a unique formal family of formulas there. The new
`RFiniteOps` requires, in the recovered relation `RecMem S`, existence of:

- empty set;
- unordered pairs (hence singletons and iterated Kuratowski pairs);
- union;
- powerset;
- Cartesian product;
- the set of all function graphs between two given recovered sets.

All quantifiers range over the actual NFU carrier, and all operations use the
same reconstructed membership. Since S is total on ambient singletons and
the objects are exactly its range, each recovered set and each operation result
is represented by an actual categorical object. The proof chooses the
corresponding source operations within the moved rank and uses transitivity
to compare restricted quantifiers with full source membership on elements of
those sets. Function graph cleanliness is checked in both directions in
`armap_iff`; the function space does not use arbitrary external Lean functions.

This is a concrete, explicit reading of the previously underspecified English
clause. It agrees with and extends the list of finite witnesses in
`finite_power_exponential_witnesses`. It does not assert unrestricted ambient
union closure (which would contradict the Holmes object-collection property).
Independent comparison should approve the precise reading or identify any
necessary correction, without editing the English freeze to accommodate code.

## Statement coverage for the independent audit

| Requirement | Syntax | Satisfaction bridge |
|---|---|---|
| Ambient sethood and extensionality | `membershipSethood`, `extensionality` | `reference_member_sethood`, `reference_extensionality` |
| Infinity, Choice, stratified comprehension | `infinity`, `choice`, `comprehension` | prior `ReferenceAmbientAxioms` and `LexicalAdequacy` |
| Original Endomorphism | `Endo` | `reference_endo`, `aendo_of_witness` |
| Recovery relation | `RecoveryGraph` | `reference_recoveryGraph` |
| Same range, every actual graph | `Obj`, `Hom` | `reference_obj_raw`, `reference_hom_raw`, `aobj_iff`, `ahom_iff`, surjectivity |
| Id and composition | `GraphCategory` | `ref_graphcategory`, `agraph_category` |
| Finite limits | `Initial`, `Terminal`, `Products`, `Equalizers` | `ainitial`, `aterminal`, `aproducts`, `aequalizers` |
| Exponential and eval | `Exponentials` | `aexponentials`, `atranspose_code` |
| Subobject classifier | `Classifier` | `aclassifier`, `atruth_code` |
| Generator and nondegeneracy | `Generator`, no arrow terminal→initial | `agenerator`, `anondegenerate` |
| NNO and epi splitting | `NNO`, `SplitEpis` | `anno`, `asplit_epis` |
| O, Sall, V, all singletons and sets of sets, subset saturation, union obstruction | `LargeSets` | `reference_large`, `alarge_of_witness` |
| Reconstructed finite operations | `RFiniteOps` | `ref_rfiniteops`, `recovered_finite_ops` |
| Whole strengthened candidate | `TargetV1Candidate` | `reference_target_v1_model` |
| Syntactic consistency | `Con` | `reference_target_v1_consistent`, `relative_consistency_ZC_LR` |

This is a mapping for an audit, not a verified independent comparator. In
particular, check formula closure, variable scoping, equivalence of the source
Choice presentation to the intended ZC, full source Separation, the exact LR
instances, the Henkin calculus and all new binder-rewrite lemmas.

## Toolchain and final verification

The original toolchain is `leanprover/lean4:v4.36.0`. No local Lean or Lake is
available, and the container cannot resolve github.com. The public Mathlib API
was checked at the documentation level: `Mathlib.Order.Filter.Ultrafilter.Defs`
contains `Ultrafilter.of`, `Ultrafilter.of_le`, `Ultrafilter.empty_notMem`,
and `Ultrafilter.em`. `Filter.empty_mem_iff_bot` is documented in
`Mathlib.Order.Filter.Basic`. The signatures at a pinned Lean 4.36.0-compatible
Mathlib revision and compilation of the new adapter remain unverified.

Start with `bash scripts/verify-draft.sh` for the dependency-light modules.
Then choose and pin a verified compatible Mathlib revision. For the isolated
final workspace, use:

```sh
bash scripts/prepare-final-workspace.sh <compatible-mathlib-rev> <new-directory>
cd <new-directory>
lake update
lake build HolmesConsistencyDraft MathlibFinal
lake env lean DraftAudit.lean
```

Commit the resulting exact manifest and toolchain. Verify the final theorem's
axiom dependencies (including transitive library dependencies), export/replay
its proof with independent checkers, compare the exact formal statements to
independently frozen source/target specifications, and execute the five locks
and seven semantic audits. The older verification scripts certify neither
this final endpoint nor statement equivalence by themselves.

## Remaining issues

The proof chain now has proposed source bodies through the candidate final
endpoint. There is no new explicit source-model or target-satisfaction
hypothesis in that endpoint. Nonetheless the whole continuation since the
conditional baseline is uncompiled; this is not merely a cosmetic verification
exercise. The kernel may expose significant repairs, in particular in the
syntactic Henkin construction, finite-support and Ramsey proof, and fresh-index
formula translations. The exact target/reference comparator and compatible
Mathlib pin are not finished. Do not claim complete formalization until those
checks succeed. MAC + Rank, or omission of LR, is not established by this
checkpoint. The statement is a metatheoretic syntactic consistency implication,
not a separate arithmetization of the proof in PA.
