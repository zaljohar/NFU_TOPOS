import MathlibFinal

/-! Explicit endpoint type checks for the Holmes project. These are not an
    independent formalization of the frozen English specification. -/
#check (Holmes.Syntactic.relative_consistency_ZC_LR :
  Holmes.Syntactic.Con Holmes.Syntactic.SourceTheory →
  Holmes.Syntactic.Con Holmes.ReferenceTargetSyntax.TargetV1Candidate)
#check (Holmes.Syntactic.relative_consistency_ZC_LR_reference :
  Holmes.Syntactic.Con Holmes.Syntactic.SourceTheory →
  Holmes.Syntactic.Con Holmes.ArbitraryReference.ReferenceTheory)
#check Holmes.ArbitraryReference.reference_derives_iff
#check Holmes.ArbitraryReference.reference_models_iff
#check Holmes.ArbitraryReference.target_v1_semantic_adequacy
