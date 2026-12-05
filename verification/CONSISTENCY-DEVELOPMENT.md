# Consistency development — historical uncompiled proof draft

**Superseded for the source weakening by [ZC-RANK-LR-DEVELOPMENT.md](ZC-RANK-LR-DEVELOPMENT.md).** In particular the current SourceSeeds interface includes an actual rank-history certificate, and new files attempt to derive it from LR. The syntactic and kernel obligations remain.

## Scope and status

The original Lean files and TARGET-v1.md are preserved. Historical verification logs concern the original conditional development, not the new code. Neither Lean nor Lake is available in the authoring environment; the toolchain could not be installed due to network restrictions. The new proofs may require substantial elaboration or mathematical corrections. There is no newly verified declaration in this draft. The absence of explicit proof placeholders is not a correctness certificate.

## New source

| Module | Intended contribution |
|---|---|
| FiniteSyntax | Finite term support, finite parameter extraction, capture-aware formula freezing and evaluation bridge |
| SkolemBridge | Witness symbols, chosen Skolem operations and term-hull witness/elementarity proofs |
| Ramsey | Arbitrary finite arity infinite Ramsey induction and simultaneous homogeneity |
| FiniteDiagrams | Finite realization of membership order and atomic indiscernibility demands |
| TermCompactness | Decisive proper filter, ground-term quotient, represented Skolem witnesses and truth lemma |
| DiagramModel | Atomic truth transfer, indiscernibles, surjectivity of the term-hull inclusion |
| SourceTransfer | First-order transfer of set operations, extensionality, and Separation into Recovered |
| SourceLaws | Explicit formula encodings of closed-rank, inductive-set, asymmetry, choice-set and well-order laws |
| ModelAssembly | Model-level assembly into reconstructed_model_from_indiscernibles, including Infinity and Choice inputs |
| ReferenceBridge | Actual ambient subtype, satisfaction bridge for existing NFU formulas, exact range-object predicate and same-witness large-set statements |
| integration/MathlibFilter.lean | Optional proper-filter extension and elimination of the explicit ultrafilter input; not in the core build |

The model-theoretic route uses a quotient of ground Skolem terms, rather than adding a full first-order compactness library to the core. Each term is evaluated in the initial source model at a finite-demand realization. Equality modulo a cofinal ultrafilter yields the quotient. The Skolem witness symbols handle the existential case of the truth lemma. Atomic demands yield the existing indiscernibility predicate and the existing shift construction. The term hull in the resulting quotient is the entire quotient up to the inclusion equivalence.

The central new intended endpoint is `Holmes.ModelTheory.reconstructed_model_from_seed_model` (ModelAssembly.lean). Inspect its full elaborated type after compiling. It requires a `Recovered` source, `SourceSeeds`, a `TruthFilter` and the tail-largeness property. These are substantial semantic hypotheses, not syntactic Con(ZFC). The optional adapter attempts to eliminate the filter hypothesis via Mathlib; it does not eliminate the source-model hypotheses. SourceSeeds requires closed ranks, not a formal proof that they are actual cumulative-hierarchy levels. Thus this endpoint alone does not establish the exact frozen construction.

## Remaining work, not mere compilation repairs

1. Compile all new core modules in dependency order. Resolve errors without weakening statements or changing the baseline target. Start with FiniteSyntax and SkolemBridge, then Ramsey, FiniteDiagrams, TermCompactness, DiagramModel, SourceTransfer, SourceLaws, ModelAssembly and ReferenceBridge. Audit every new proof body.
2. Select a compatible pinned first-order logic library or implement a proof calculus and completeness. The Foundation source has `LO.FirstOrder.satisfiable_of_consistent` (Foundation.FirstOrder.Completeness); compatibility with Lean 4.36.0 is unverified. Repository: https://github.com/FormalizedFormalLogic/Foundation . Do not substitute semantic satisfiability for syntactic consistency. Provide exact syntactic ZFC axioms including Separation and Replacement schemas and Choice.
3. Prove translation of formulas with finite parameters and Kuratowski terms into pure source membership syntax. Extract Recovered from a model of those exact ZFC axioms. Derive SourceSeeds, including choice and internal well-orders. Prove internally the existence of V_(omega*(n+2)) for every externally standard n, their strict membership increase, transitivity, closure and containment of the internal omega. Preserve the fact that these are actual limit ranks by including and transferring a first-order cumulative-rank predicate (not just the ClosedRank laws). In ZFC these follow by ordinal arithmetic, cumulative hierarchy recursion, Foundation, and the well-ordering theorem; they still need Lean proofs and the appropriate satisfaction bridges. Do not assume that the model is externally well founded or standard.
4. Compile the optional ultrafilter adapter with a compatible pinned Mathlib revision or replace it with a verified proper filter extension argument. Relevant public API: Mathlib.Order.Filter.Ultrafilter.Defs, Ultrafilter.of, Ultrafilter.of_le, Ultrafilter.em. Repository: https://github.com/leanprover-community/mathlib4 . The API has not been compiled against the project's toolchain. Do not add an unproved ultrafilter existence axiom to conceal this step.
5. Encode the entire frozen target as an independently written first-order theory. ReferenceBridge is only a partial semantic adequacy bridge; it is NOT the reference theory. Encode original Endomorphism, exact E graph, all ambient graph laws, all ETCS universal properties on arbitrary represented objects and graphs, and all large-set clauses. Use the same S witness throughout. Prove full stratification schema coverage (including freshening of shadowed variables), and all required target-sentence satisfaction theorems. Preserve actual Kuratowski pairing. Prove equivalence between the reference homs and BHom in both directions.
6. Use syntactic soundness to infer Con(FrozenHolmesTarget) from the resulting target model. Only then state and prove the final theorem with sole hypothesis syntactic Con(ZFC). No existence-of-model, rank, choice, indiscernibility, filter or satisfaction hypothesis may remain. This is a metatheorem in Lean, not automatically an arithmetization in PA.
7. Run all original and new kernel checks, independent checker, axiom dependency inspection and independent statement comparator. The historical five-lock/seven-audit results do not verify the new draft. The included verify-draft.sh only checks the hash, builds and prints selected axiom dependencies.

## MAC + Rank

Keep this separate. The new construction still uses full first-order Separation and assumes a sequence of suitable infinite closed ranks. The ordinary model V_(omega+omega) illustrates why Rank does not directly guarantee a limit rank above omega. Neither a reduction to MAC + Rank nor a strict consistency-strength separation has been proved. Do not weaken the frozen ZFC target to attempt this reduction.
