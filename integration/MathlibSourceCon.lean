import Holmes.CompletenessAssembly
import MathlibFilter

/-! Optional adapter; the Mathlib dependency is still not pinned or checked.
This endpoint has the exact original source Con as its sole input, but
its conclusion remains semantic ETCS + syntactic ambient NFU, not the
full syntactic Holmes target. -/
namespace Holmes.Syntactic
open Holmes.ModelTheory

theorem reconstructed_from_source_con_with_ultrafilter
    (hc : Con SourceTheory) :
    ∃ (W : Type) (D : RankData W), LimitRankSyntax.Holds D.M D.rank ∧
      D.SatisfiesNFU ∧ D.SatisfiesETCS ∧ Con RankData.AmbientAxiom ∧
      ∃ I S r, D.EndomorphismWitness I S ∧
        (∀ u y, D.BEdge S u y ↔ ∃ x, D.In x ∧ u = D.Bsingle x ∧ y = D.j x) ∧
        D.BSet r ∧ (∀ z, D.Bmem z r ↔ ∃ x y, D.In x ∧ D.In y ∧
          (∃ image, D.BEdge S (D.Bsingle y) image ∧ D.Bmem x image) ∧ z = D.Bpair x y) ∧
        D.ReferenceLargeSets S D.O D.allSets D.V :=
  reconstructed_from_source_con hc (demandTruthFilter (Demand SkolemSymbol))
    (demandTail_large (Demand SkolemSymbol))

end Holmes.Syntactic
