import Holmes.ContinuationAssembly
import MathlibFilter

/-! Optional adapter. Compile with integration/ on LEAN_PATH after pinning
compatible Mathlib. The cofinal filter is no longer an explicit premise;
the syntactic Henkin certificate still is. Not a relative consistency proof. -/
namespace Holmes.Syntactic
open Holmes.ModelTheory

theorem reconstructed_from_certificate_with_ultrafilter
    (C : Henkin.Certificate SourceTheory) :
    ∃ (W : Type) (D : RankData W), LimitRankSyntax.Holds D.M D.rank ∧
      D.SatisfiesNFU ∧ D.SatisfiesETCS ∧ Con RankData.AmbientAxiom ∧
      ∃ I S r, D.EndomorphismWitness I S ∧
        (∀ u y, D.BEdge S u y ↔ ∃ x, D.In x ∧ u = D.Bsingle x ∧ y = D.j x) ∧
        D.BSet r ∧ (∀ z, D.Bmem z r ↔ ∃ x y, D.In x ∧ D.In y ∧
          (∃ image, D.BEdge S (D.Bsingle y) image ∧ D.Bmem x image) ∧ z = D.Bpair x y) ∧
        D.ReferenceLargeSets S D.O D.allSets D.V :=
  reconstructed_from_henkin_certificate C (demandTruthFilter (Demand SkolemSymbol))
    (demandTail_large (Demand SkolemSymbol))

end Holmes.Syntactic
