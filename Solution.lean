import NFUTopos
namespace NFUTopos
/-- The categorical endpoint is supplied as uncompiled proof source. -/
theorem topos_from_axioms : ToposFromAxiomsGoal := topos_from_axioms_proof
/-- Exact frozen semantic endpoint: source written, uncompiled. -/
theorem relative_model_consistency : RelativeModelGoal := ZFCConcrete.relative_model_consistency_proof
/-- Exact syntactic endpoint. No model existence, automorphism or Henkin
    hypothesis is added to the source consistency premise. -/
theorem relative_syntactic_consistency : RelativeSyntacticGoal := by
  intro hz
  have hm : HasZFCModel := Deductive.hasZFCModel_of_con hz
  obtain ⟨U,N,hN,_⟩ := relative_model_consistency hm
  exact Deductive.conTarget_of_axioms hN
end NFUTopos
