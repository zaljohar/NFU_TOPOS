# Weaker source for the unchanged Holmes target

ZC denotes Zermelo set theory with Extensionality, Empty Set, Pairing, Union, Power Set, Infinity, Foundation, full first-order Separation in the pure membership language, and Choice (equivalently, the well-ordering principle). Replacement is not an axiom. This convention includes Foundation explicitly.

Rank means that each set is a subset of a cumulative-hierarchy rank whose history exists. It is retained in the requested source theory, but the mathematical argument below does not use it independently of LR.

For an ordinal l, a rank history through l is an actual set-coded function h with domain l+1, using Kuratowski pairs, satisfying for every i ≤ l and every x:

    x ∈ h(i) iff ∃ k ∈ i (x ⊆ h(k)).

Here the right side is a first-order formula with graph evaluation expanded. It expresses the usual recursion V_i = union_{k<i} P(V_k), including i=0. The existence of the graph h is part of the formula, not an assumption that Replacement is available. A good rank is h(l) for a nonzero limit ordinal l containing an inductive ordinal (equivalently, l>omega). In Zermelo with Foundation and Infinity this is exactly an existing limit rank above omega with a represented history.

LR is the scheme, for every externally standard positive integer n, asserting a membership-increasing chain of n good ranks. It is not a single assertion of an internally infinite sequence or of a cofinal class of ranks. In the code, LRsentence n uses chains of length n+1. The history formula and the finite chain scheme are in LimitRankSyntax.lean and WeakSource.lean. ZCSourceSyntax.lean proposes an explicit source axiom family using Kuratowski terms as definitional abbreviations; the elimination of those terms into pure membership syntax and the full semantic extraction/completeness bridges have not yet been kernel verified or completed.

Requested new metatheorem:

    Con_syn(ZC + Rank + LR) -> Con_syn(FrozenHolmesTarget).

The target is still specification/TARGET-v1.md with its original hash and its original ZFC endpoint as a reference. Proving the weaker source implication does not authorize any change to that file. The math proof also establishes the original ZFC bound, since ZFC proves every LR instance. No arithmetized implication within PA or within ZC itself is asserted.
