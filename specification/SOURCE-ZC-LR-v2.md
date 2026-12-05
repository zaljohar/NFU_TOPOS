# Source specification: ZC + LR, no Rank

The conventions in SOURCE-ZC-RANK-LR-v1.md apply, except that the general Rank axiom is omitted. No Replacement axiom is present. Full first-order Separation, Foundation and Choice (expressed by well-ordering) are retained. LR is the external scheme asserting arbitrarily long finite membership-increasing chains of existing cumulative-hierarchy limit ranks above an inductive ordinal. Each history is an actual represented graph. The proof does not assume an internal sequence of all these ranks.

Lean declarations introduced by this revision:

- ZCSourceSyntax.ZCLRAxiom: the new source family in the definitional Kuratowski language, excluding Rank.
- ZCSourceSyntax.Relational.compile: eliminates Kuratowski terms into equality and membership using fresh variables for their unique values. The output has no sethood atoms.
- ZCSourceSyntax.Relational.PureZCLR: image of ZCLRAxiom under the relational compiler.
- Syntactic.SourceTheory: the same family in the shared first-order relational syntax.
- Syntactic.Con: absence of a finite derivation of falsity in the explicitly stated classical Hilbert calculus.
- Syntactic.RequestedRelativeConsistency: the intended implication to the candidate encoded target. This is a proposition definition, not a proof.

The source presentation uses the common equality/membership/sethood syntax with sethood absent from every source axiom. Its interpretations are irrelevant to source axiom satisfaction. A completeness/adequacy proof for the exact calculus and a comparison against the ordinary syntactic consistency notion are still required. The intended mathematical source remains ordinary pure-membership Zermelo set theory with Choice and the LR scheme, not a stronger theory with a freely chosen pair symbol. No extra model or metatheoretic hypothesis is allowed at the final endpoint.

TARGET-v1.md and its existing SHA-256 certificate are unchanged. The new source specification is supplemental, not an amendment to the target.
