# ZC + LR: protected-name completeness continuation

## Status

Uncompiled Lean source checkpoint, continuing `Holmes_Topos_ZC_LR_Henkin_Target_Continuation_UNVERIFIED.zip`. The original 44 `Holmes/*.lean` modules and the frozen `specification/TARGET-v1.md` are preserved byte-for-byte. The general Rank axiom and Replacement are not added. The target's original Endomorphism axiom and Kuratowski pairs are unchanged. No new explicit axiom or proof placeholder is introduced in the new modules. This is not a kernel certification; the Lean and Lake executables are absent. All new declarations below have proposed proof bodies and may require elaboration and proof repairs.

## Main mathematical development: completeness of the original calculus

The earlier `Henkin.Certificate` was an undischarged syntactic saturation assumption. This revision implements a proposed derivation of that certificate from the original syntactic `Con T`, not from semantic satisfiability or from a modified consistency predicate.

### 1. Protected-name proof system (`ProtectedProofs.lean`)

Use the same Hilbert logical axioms as the original `Derives`. Restrict only universal generalization: a name protected in the current proof context cannot be generalized. The theorem `erase` maps such a proof to an original Hilbert proof. Consequently `of_con` derives consistency of the protected calculus from original consistency, without any stronger assumption. `transport` weakens axioms and removes protection; it does NOT add protection to arbitrary derivations. `deduction` is available when every free name of the adjoined premise is protected. This is the exact hypothesis needed in the generalization case. `decide_consistent` implements consistency-preserving decisions over those parameter sentences.

### 2. Fresh witnesses even with shadowed binders

The previous strict `Safe` relation can block the tempting reverse substitution of a constant back to its original bound variable, even when the substitution would not capture any free occurrence. Do not assume this reverse side condition.

The new `uninstantiate` proof instead uses forward equality substitution on the negated original body. Write q = subst(i,c,p), where c is a fresh unprotected name, and Safe(i,c,p) holds. Suppose forall c q has been derived. In an auxiliary proof, protect every name except c. Adjoin the two premises forall c q and not p, both closed over that protection. Instantiate forall c q at c to get q (self substitution is safe). From i=c and not p the original equality-substitution axiom gives not q; hence derive not(i=c). Generalize on c, instantiate that last atomic negation at i, and contradict i=i. Discharge not p by classical logic and discharge forall c q by deduction. Remove the auxiliary protection and apply the resulting implication to the given derivation of forall c q. This derives p without any reverse substitution or binder-freshness assumption on i.

For `fresh_witness`, start with a consistent protected theory and a derivation of not forall i p. Reserve a fresh odd name c, and adjoin not q. If this extension is inconsistent, deduction and double-negation elimination give q in the old theory with the enlarged protection. Remove the extra protection, generalize c, apply `uninstantiate`, and generalize i. This contradicts the original negative universal. Thus witness adjunction preserves consistency. All steps remain within the original Hilbert axiom basis.

### 3. Fair finite-stage scheduling (`ProtectedHenkin.lean`)

At every stage the set of protected names is a finite initial bound on odd names. All theory axioms have their free names within that protected set. Use `formulas n` from the existing finite exhaustion to visit every parameter sentence (odd free names, even bound names). Enlarge the bound to cover the current sentence, decide it consistently, and for a negatively decided universal adjoin a witness with a new odd name beyond the bound. `advance_exists` is the local extension proof. The chain `stages` schedules all decisions and witnesses. At the union use protection of ALL odd names. Any proof in the union with this fixed protection has its axioms at a finite stage (`proof_at_stage`); removal of excess protection then contradicts consistency of that stage if the proof proves falsity. No assumption of compactness or satisfaction is used in this syntactic part.

### 4. Saturation (`ProtectedSaturation.lean`)

Use provability in the protected union as the saturated theory. Derive all fields of the existing `Henkin.Saturated` structure. The implication condition uses decisions and classical explosion; the universal-counterexample condition comes from the fair witness schedule. Equality symmetry and membership congruence use a spare even variable for an unaffected coordinate before instantiating it, so coincident coordinates do not accidentally undergo two replacements. `certificate_of_stage` connects this to the preexisting quotient truth lemma.

### 5. Conservativity of source grounding (`SourceConservativity.lean`)

Universally closing each source axiom preserves original consistency, since those closures are derivable in the original global-generalization calculus. Rename the closures by i -> 2i. To reflect a proof of falsity back to the source, take its finite axiom support and choose N above every original variable name in the finite preimages. Use the globally injective permutation that sends even 2i<N*2 to i, odd 2i+1<N*2 to N+i, and fixes names >=2N. It inverts even-renaming on every name in the finite source support, while preserving the distinctness and Safe conditions of all proof steps. It is not a noninjective global inverse of doubling. `rename_proof`, `even_con` and `closed_con` implement this argument.

The initial theory has no free names. To derive each ground instance from the closed and even-renamed original axiom, instantiate its outer quantifier list by odd constant names. The existing capture-safe `ground` and `subst_ground` lemmas, plus `NoAlias`, implement the updates and handle shadowed original binders. `initial_instances` gives all instances, not just instances for one fixed assignment.

The intended new declarations are:

```
Holmes.Syntactic.Protected.certificate_of_con
    {T : F -> Prop} (h : Con T) : Henkin.Certificate T

Holmes.Syntactic.Protected.complete
    {T : F -> Prop} (h : Con T) :
      exists (U : Type) (point : U) (E : U -> U -> Prop)
        (S : U -> Prop), Models E S T
```

The first is a noncomputable definition with a proposed proof body; the second invokes the preexisting truth lemma. These remove the explicit Henkin-certificate premise at the source-code level. Neither is kernel-verified. They must be checked against the original proof rules, particularly binder-sensitive substitution, proof reflection, and the finite-stage consistency argument.

## Assembly and precise remaining boundary

`CompletenessAssembly.lean` invokes `reconstructed_from_henkin_certificate` using `Protected.certificate_of_con`. Its new endpoint `reconstructed_from_source_con` has the exact original syntactic `Con SourceTheory` and the cofinal filter/tails as premises. The optional `integration/MathlibSourceCon.lean` applies the previous ultrafilter adapter so its endpoint `reconstructed_from_source_con_with_ultrafilter` has only original source consistency as an explicit premise. Mathlib is still unpinned and this integration path is not built by the default project; check compatible versions before compiling. The conclusion of both endpoints remains the rank-model package, ambient NFU consistency and the same-witness reconstruction/large-set package, NOT syntactic consistency of the complete target.

`candidate_consistency_of_reconstruction` supplies the final soundness step once satisfaction of `ReferenceTargetSyntax.reconstructionSentence` has been established on the same model as the ambient axioms. Its reconstruction satisfaction premise is deliberately explicit.

## Target discrepancy and remaining work

The prior `FrozenTargetCandidate` does not yet encode the frozen text's separate assertion of reconstructed finite operations on objects. The existing candidate reconstruction sentence is the conjunction of Endo, RecoveryGraph, LargeSets and ETCS. Do not treat the unchanged target-file hash or a proof of `Con FrozenTargetCandidate` as sufficient to verify the exact frozen specification. Independently spell out the finite-operations assertion in recovered membership (with its connection to the same S and the represented objects), justify its precise scope against the original text, and incorporate it into the candidate reference theory before freezing an exact syntactic comparator. The original frozen Markdown is not modified in this continuation.

Outstanding substantive tasks:

1. Complete the reference-syntax satisfaction proof of Endo, RecoveryGraph and LargeSets, all using the same S; RecoveryGraph and the semantic witnesses are already drafted in the previous modules.
2. Finish the syntax-level ETCS comparison, including arbitrary object and arrow codes, arbitrary product witnesses, equalizers, exponentials, classifier, generator, nondegeneracy, NNO and splitting of epimorphisms. Use the existing category isomorphism and exact clean-graph comparison, not quantification only over specially chosen arrows.
3. Address the reconstructed finite-operations assertion and independently compare the resulting complete target axiom family with TARGET-v1. The candidate consistency endpoint remains a candidate until this audit is done.
4. Pin and compile the optional ultrafilter dependency (or supply an independently checked replacement), and check all previously drafted source-model, LR, Skolem/Ramsey and compactness bridges. Source `complete` alone does not establish model assembly.
5. Apply soundness to obtain the final syntactic relative consistency theorem with no residual certificate, model, rank, filter or target-satisfaction premise. Re-run the five locks and seven semantic audits and independent kernel replay. Do not claim an arithmetized theorem in PA unless that is separately formalized.

MAC + Rank reduction remains open and separate. The source in this continuation is ZC + LR, with full Separation and the finite limit-rank history scheme.
