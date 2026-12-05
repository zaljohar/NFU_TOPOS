import Holmes.ArbitraryReference
import Holmes.IndependentAmbient
import MathlibFilterV2

/-! Final syntactic implication and the corresponding semantic model
    read-back. The source and target theories live in the same calculus. -/
namespace Holmes.Syntactic
open Holmes.ModelTheory
open Holmes.ReferenceTargetSyntax

theorem relative_consistency_ZC_LR : Con SourceTheory → Con TargetV1Candidate := by
  intro hc
  exact relative_consistency_ZC_LR_with_filter hc
    (FinalFilter.truthFilter (Demand SkolemSymbol)) (FinalFilter.tail_large (Demand SkolemSymbol))

theorem reference_model_exists_ZC_LR (hc : Con SourceTheory) :
    ∃ (W : Type) (D : RankData W), LimitRankSyntax.Holds D.M D.rank ∧
      D.AmbientReference ∧ D.ReconstructionReference := by
  obtain ⟨W,D,hRank,hNFU,hETCS,_⟩ := reconstructed_from_source_con hc
    (FinalFilter.truthFilter (Demand SkolemSymbol)) (FinalFilter.tail_large (Demand SkolemSymbol))
  exact ⟨W,D,hRank,D.target_v1_semantic_adequacy.1 (D.reference_target_v1_model hNFU hETCS)⟩

theorem relative_consistency_ZC_LR_reference : Con SourceTheory → Con ArbitraryReference.ReferenceTheory :=
  fun h => ArbitraryReference.reference_consistency_iff.2 (relative_consistency_ZC_LR h)

#print axioms relative_consistency_ZC_LR
end Holmes.Syntactic
