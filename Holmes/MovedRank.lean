import Holmes.Indiscernibles
import Holmes.NFUModel

namespace Holmes.ModelTheory

universe u v

/-- The rank properties used downstream, stated before choosing an
    automorphism. In ZFC these are properties of a suitable limit rank. -/
structure ClosedRank {U : Type u} (M : Recovered U) (rank : U) : Prop where
  transitive : ∀ x y, M.E x y → M.E y rank → M.E x rank
  empty_in : M.E M.empty rank
  upair_in : ∀ x y, M.E x rank → M.E y rank → M.E (M.upair x y) rank
  union_in : ∀ x, M.E x rank → M.E (M.union x) rank
  power_in : ∀ x, M.E x rank → M.E (M.power x) rank
  subset_in : ∀ a b, M.E a rank → (∀ x, M.E x b → M.E x a) → M.E b rank
  rank_not_self : ¬ M.E rank rank

section

variable {Symbol : Nat → Type v} {U : Type u}
variable (operations : ∀ {n}, Symbol n → (Fin n → U) → U)
variable (R : U → U → Prop) (g : Int → U)

/-- A downward shift on indiscernible rank names supplies exactly the
    automorphism used by the Boffa model. The source membership structure
    on the term hull is required to agree with the ambient relation. -/
noncomputable def movedRankOfIndiscernibles
    (h : AtomicallyIndiscernible operations R g)
    (M : Recovered (TermHull operations g))
    (membership : ∀ x y, M.E x y ↔ R x.val y.val)
    (closed : ClosedRank M (named operations g 0))
    (increasing : ∀ i j, i < j → R (g i) (g j)) :
    RankData (TermHull operations g) where
  M := M
  j := hullShift operations g (-1)
  inv := hullShift operations g 1
  left x := by
    simpa using hullShift_inverse operations R g h (-1) x
  right x := by
    simpa using hullShift_inverse operations R g h 1 x
  preserve x y :=
    (membership _ _).trans ((hullShift_preserves operations R g h (-1) x y).trans
      (membership _ _).symm)
  rank := named operations g 0
  lower_in := by
    rw [hullShift_named operations R g h]
    exact (membership _ _).2 (increasing (0 + (-1)) 0 (by omega))
  transitive := closed.transitive
  empty_in := closed.empty_in
  upair_in := closed.upair_in
  union_in := closed.union_in
  power_in := closed.power_in
  subset_in := closed.subset_in
  rank_not_self := closed.rank_not_self

theorem reconstructed_model_from_indiscernibles
    (h : AtomicallyIndiscernible operations R g)
    (M : Recovered (TermHull operations g))
    (membership : ∀ x y, M.E x y ↔ R x.val y.val)
    (closed : ClosedRank M (named operations g 0))
    (increasing : ∀ i j, i < j → R (g i) (g j))
    (choice : HasChoiceSets M.E (fun _ => True)) :
    let D := movedRankOfIndiscernibles operations R g h M membership closed increasing
    D.SourceDedekindInfinity → D.InternalWellOrders →
      D.SatisfiesNFU ∧ D.SatisfiesETCS ∧ ∃ I S, D.EndomorphismWitness I S ∧
        ∀ x y, D.In y → (D.M.E x y ↔
          ∃ image, D.BEdge S (D.Bsingle y) image ∧ D.Bmem x image) := by
  intro D infinity ordering
  exact D.reconstructed_model_from_source infinity choice ordering

end

end Holmes.ModelTheory
