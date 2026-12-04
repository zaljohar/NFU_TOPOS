# V0.2 verification boundary

This revision adds proof source for all categorical operations, universal properties, graph-level category laws, no domination, non-sethood of the domain and its empty part, and the conditional exact target-model endpoint. The 23 generated comprehension instances have independently checked integer type assignments; this is not a Lean elaboration result.

The frozen specifications and comparator configuration from V0.1 are unchanged. The exact model-existence endpoint is still not proved. In particular, do not treat `target_from_presentation` as the relative-consistency theorem.

The remaining model bridge must (i) establish a genuine first-order model of ZFC from syntactic consistency, (ii) produce an omega-nonstandard rank-shifting automorphism by the Skolem/indiscernible argument, (iii) construct the actual RankCut, Presentation and ShiftData from that same model, including each definability/separation assertion, and (iv) apply `target_from_presentation`. The source bridge may reuse genuine kernel-checked theorems of first-order logic, but no custom assumptions may be added to the headline theorem. The syntactic theory coding and soundness/completeness equivalences must also be formalized and frozen before passing verification.

All Lean source remains uncompiled. Neither the native kernel nor any external checker has run. The static checks do not establish soundness, category law correctness, or axiom fidelity. All seven semantic audits remain open. The script intentionally exits nonzero, and the Challenge fixtures are not imported into the solution.
