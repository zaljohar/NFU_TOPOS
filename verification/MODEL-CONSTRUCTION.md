# Source model construction and remaining formalization

The following describes the source inputs to
`reconstructed_model_from_source`. The term-hull shift and moved-rank
steps now have Lean theorems. The construction from syntactic consistency
and the derivation of the source hull's set-theoretic hypotheses remain
outside Lean.

Assume syntactic consistency of ZFC. By first-order completeness, take a
model of ZFC and expand it to a countable Skolem language. Use the
definable class of limit ordinals strictly above the model's omega.
Introduce constants indexed by the integers, required to enumerate
increasing indiscernibles from that class for the entire Skolem language.

For a finite fragment of the indiscernibility requirements and its
finitely many indices, take a sufficiently large finite increasing
sequence from the definable class. Color each subsequence of each
relevant arity by the finite truth vector of the formulas of that arity.
Finite Ramsey, iterated across the finitely many arities, supplies enough
indiscernibles for the fragment. Compactness yields a model of the full
expanded theory. Its Skolem hull on the indiscernibles is elementary.
Shifting every integer index down by one acts on the Skolem hull by
shifting each term's arguments. Indiscernibility applied to equality of
terms proves well-definedness and applied to atomic statements proves
preservation. Shifting up is inverse.

Choose alpha to be the indiscernible at index zero, and take the model's
V_alpha as the source rank. Rank formation is definable and unique in
ZFC. The shift therefore sends V_alpha to the strictly earlier
V_(j(alpha)), which belongs to V_alpha. The limit condition supplies
transitivity and closure under pairing, union, powerset and subsets.
Foundation gives non-self-membership and the two-cycle prohibition.
Since alpha is strictly above omega, the source omega is in V_alpha
and gives the inductive-set input to `sourceInfinity_of_inductiveSet`.
ZFC supplies both choice sets for disjoint families and well-orders of
each set. A source well-order applies to all subsets represented in
the model, which gives `InternalWellOrders`. Separation here is for
the set-theoretic reduct, with parameters, rather than Separation in
the language containing the external shift.

Lean verifies the shift on terms modulo equality, its inverse, and its
preservation of the ambient membership relation and all signature
operations. With the rank closure and membership hypotheses,
`movedRankOfIndiscernibles` constructs the actual RankData used downstream.
The Tarski–Vaught theorem proves elementarity in the represented
membership language once existential witness closure is supplied.

Formalization still needs a first-order library or equivalent proofs for
Skolemization, compactness, the existence of indiscernibles, and the
witness closure and set-theoretic hypotheses of the reduct. It also needs interpretation of the source ZFC axioms
into the Lean model interfaces, formal source and target consistency
predicates, and a soundness bridge for the exact target axioms. The
conditional model theorem certifies the mathematical construction
after those model inputs have been supplied.
