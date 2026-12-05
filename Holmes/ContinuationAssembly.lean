import Holmes.ReferenceReconstruction
import Holmes.HenkinModel
import Holmes.ArbitraryProducts

/-! An honest intermediate endpoint. This is NOT the requested relative
consistency theorem: the syntactic Henkin certificate and the filter remain
inputs, and the complete reconstruction/ETCS reference sentence has not yet
been assembled. It combines the new ambient syntax with the existing model. -/
namespace Holmes.Syntactic
open Holmes.ModelTheory
open Holmes.ModelTheory.ZCSourceSyntax.Relational

/-- From a Henkin certificate for the exact pure ZC+LR source and the
cofinal filter, build the moved rank, NFU/ETCS packages, and syntactic
consistency of the reference ambient NFU axioms. -/
theorem reconstructed_from_henkin_certificate
    (C : Henkin.Certificate SourceTheory)
    (Flt : TruthFilter (List (Demand SkolemSymbol)))
    (tails : ∀ d, Flt.large (fun ds => d ∈ ds)) :
    ∃ (W : Type) (D : RankData W), LimitRankSyntax.Holds D.M D.rank ∧
      D.SatisfiesNFU ∧ D.SatisfiesETCS ∧ Con RankData.AmbientAxiom ∧
      ∃ I S r, D.EndomorphismWitness I S ∧
        (∀ u y, D.BEdge S u y ↔ ∃ x, D.In x ∧ u = D.Bsingle x ∧ y = D.j x) ∧
        D.BSet r ∧ (∀ z, D.Bmem z r ↔ ∃ x y, D.In x ∧ D.In y ∧
          (∃ image, D.BEdge S (D.Bsingle y) image ∧ D.Bmem x image) ∧ z = D.Bpair x y) ∧
        D.ReferenceLargeSets S D.O D.allSets D.V := by
  obtain ⟨W,D,hRank,hNFU,hETCS,_⟩ :=
    (Henkin.pure_source_of_certificate C).reconstructed_from_pure_ZCLR_model Flt tails
  exact ⟨W,D,hRank,hNFU,hETCS,D.ambient_syntactic_consistency hNFU,D.same_witness_reference_full⟩

end Holmes.Syntactic
