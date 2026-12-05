import Holmes.ContinuationAssembly
import Holmes.SourceConservativity

/-! The source side of the relative consistency proof now starts at the
original syntactic Con, not a Henkin certificate. The remaining filter
and reference-target adequacy obligations are deliberately visible. -/
namespace Holmes.Syntactic
open Holmes.ModelTheory
open Holmes.ModelTheory.ZCSourceSyntax.Relational

theorem reconstructed_from_source_con
    (hc : Con SourceTheory)
    (Flt : TruthFilter (List (Demand SkolemSymbol)))
    (tails : ∀ d, Flt.large (fun ds => d ∈ ds)) :
    ∃ (W : Type) (D : RankData W), LimitRankSyntax.Holds D.M D.rank ∧
      D.SatisfiesNFU ∧ D.SatisfiesETCS ∧ Con RankData.AmbientAxiom ∧
      ∃ I S r, D.EndomorphismWitness I S ∧
        (∀ u y, D.BEdge S u y ↔ ∃ x, D.In x ∧ u = D.Bsingle x ∧ y = D.j x) ∧
        D.BSet r ∧ (∀ z, D.Bmem z r ↔ ∃ x y, D.In x ∧ D.In y ∧
          (∃ image, D.BEdge S (D.Bsingle y) image ∧ D.Bmem x image) ∧ z = D.Bpair x y) ∧
        D.ReferenceLargeSets S D.O D.allSets D.V :=
  reconstructed_from_henkin_certificate (Protected.certificate_of_con hc) Flt tails

/-- This is a proved-by-soundness bridge, not a postulated target model.
Its *explicit* remaining input is satisfaction of the reconstruction
sentence for the same rank model. It does not assert that the candidate
encoding includes every assertion of the frozen English specification. -/
theorem candidate_consistency_of_reconstruction {U : Type} (D : RankData U)
    (hNFU : D.SatisfiesNFU)
    (hrec : ∀ ρ : Val D.Ambient, D.RefEval ρ ReferenceTargetSyntax.reconstructionSentence) :
    Con FrozenTargetCandidate := by
  apply consistent_of_model D.ambientMember D.ambientSet ⟨D.M.empty,D.empty_in⟩
  intro p hp ρ
  cases hp with
  | ext => exact D.reference_extensionality ρ
  | sethood => exact D.reference_member_sethood ρ
  | infinity => exact D.reference_infinity hNFU.infinity ρ
  | choice => exact D.reference_choice hNFU.choice ρ
  | comprehension φ hφ => exact D.reference_comprehension φ hφ ρ
  | reconstruction => exact hrec ρ

end Holmes.Syntactic
