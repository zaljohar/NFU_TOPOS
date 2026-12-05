import Holmes.SourceTransfer
import Holmes.LimitRankSyntax

/-! The first-order laws used in the compactness transfer. These sentences
    are consequences of ZFC, not replacements for its axiom schema. The
    upstream proof of those consequences from syntactic ZFC remains separate. -/
namespace Holmes.ModelTheory
universe u v

namespace SourceLaw

def rank {A : Type u} (r : A) : Formula A :=
  .and (.all 0 (.all 1 (.imp (.and (.mem (v 0) (v 1)) (.mem (v 1) (k r))) (.mem (v 0) (k r)))))
  (.and (.ex 1 (.and (.mem (v 1) (k r)) (.all 0 (.not (.mem (v 0) (v 1))))))
  (.and (.all 1 (.all 2 (.imp (.and (.mem (v 1) (k r)) (.mem (v 2) (k r)))
    (.ex 3 (.and (.mem (v 3) (k r)) (.all 0 (.iff (.mem (v 0) (v 3))
      (.or (.eq (v 0) (v 1)) (.eq (v 0) (v 2))))))))))
  (.and (.all 1 (.imp (.mem (v 1) (k r)) (.ex 2 (.and (.mem (v 2) (k r))
    (.all 0 (.iff (.mem (v 0) (v 2)) (.ex 3 (.and (.mem (v 3) (v 1)) (.mem (v 0) (v 3))))))))))
  (.and (.all 1 (.imp (.mem (v 1) (k r)) (.ex 2 (.and (.mem (v 2) (k r))
    (.all 0 (.iff (.mem (v 0) (v 2)) (.all 3 (.imp (.mem (v 3) (v 0)) (.mem (v 3) (v 1))))))))))
  (.and (.all 1 (.all 2 (.imp (.and (.mem (v 1) (k r)) (.all 0 (.imp (.mem (v 0) (v 2)) (.mem (v 0) (v 1)))))
    (.mem (v 2) (k r))))) (.not (.mem (k r) (k r))))))))

def inductiveIn {A : Type u} (r : A) : Formula A :=
  .ex 1 (.and (.mem (v 1) (k r))
    (.and (.ex 2 (.and (.mem (v 2) (v 1)) (.all 0 (.not (.mem (v 0) (v 2))))))
      (.all 2 (.imp (.mem (v 2) (v 1)) (.ex 3 (.and (.mem (v 3) (v 1))
        (.all 0 (.iff (.mem (v 0) (v 3)) (.or (.mem (v 0) (v 2)) (.eq (v 0) (v 2)))))))))))

def asymmetric {A : Type u} : Formula A := .all 0 (.all 1 (.imp (.mem (v 0) (v 1)) (.not (.mem (v 1) (v 0)))))

def choice {A : Type u} : Formula A :=
  .all 0 (.imp (.and
    (.all 1 (.imp (.mem (v 1) (v 0)) (.ex 2 (.mem (v 2) (v 1)))))
    (.all 1 (.all 2 (.all 3 (.imp (.mem (v 1) (v 0)) (.imp (.mem (v 2) (v 0))
      (.imp (.mem (v 3) (v 1)) (.imp (.mem (v 3) (v 2)) (.eq (v 1) (v 2))))))))))
    (.ex 4 (.and
      (.all 3 (.imp (.mem (v 3) (v 4)) (.ex 1 (.and (.mem (v 1) (v 0)) (.mem (v 3) (v 1))))))
      (.all 1 (.imp (.mem (v 1) (v 0)) (.ex 2 (.and (.mem (v 2) (v 1))
        (.and (.mem (v 2) (v 4)) (.all 3 (.imp (.mem (v 3) (v 1))
          (.imp (.mem (v 3) (v 4)) (.eq (v 3) (v 2)))))))))))))

def wellOrder {A : Type u} : Formula A :=
  .all 0 (.ex 1 (.and
    (.all 2 (.all 3 (.imp (.mem (v 2) (v 0)) (.imp (.mem (v 3) (v 0))
      (.or (.eq (v 2) (v 3)) (.or (.mem (.pair (v 2) (v 3)) (v 1)) (.mem (.pair (v 3) (v 2)) (v 1))))))))
    (.all 4 (.imp (.all 2 (.imp (.mem (v 2) (v 4)) (.mem (v 2) (v 0))))
      (.imp (.ex 2 (.mem (v 2) (v 4))) (.ex 2 (.and (.mem (v 2) (v 4))
        (.all 3 (.imp (.mem (v 3) (v 4)) (.not (.mem (.pair (v 3) (v 2)) (v 1))))))))))))

end SourceLaw

/-- A rank contains an actual internally inductive set. -/
def InductiveIn {U : Type u} (M : Recovered U) (r : U) : Prop :=
  ∃ a, M.E a r ∧ M.E M.empty a ∧ ∀ x, M.E x a →
    ∃ y, M.E y a ∧ ∀ z, M.E z y ↔ M.E z x ∨ z = x

def AllInternalWellOrders {U : Type u} (M : Recovered U) : Prop :=
  ∀ a, ∃ order,
    (∀ x w, M.E x a → M.E w a → x = w ∨ M.Edge order x w ∨ M.Edge order w x) ∧
    (∀ i, M.Sub i a → (∃ x, M.E x i) → ∃ x, M.E x i ∧ ∀ w, M.E w i → ¬ M.Edge order w x)

namespace SourceLaw
variable {U : Type u} (M : Recovered U)

theorem rank_adequate (r : U) (ρ : Val U) : (rank r).eval M.E M.pair ρ ↔ ClosedRank M r := by
  simp (config := { decide := true }) only [rank,Formula.eval,Term.eval,put,ite_true,ite_false]
  constructor
  · rintro ⟨ht,⟨e,he,heSpec⟩,hp,hu,hpow,hsub,hself⟩
    refine ⟨fun x y hx hy => ht x y ⟨hx,hy⟩,?_,?_,?_,?_,fun a b ha hb => hsub a b ⟨ha,hb⟩,hself⟩
    · have hEq : e = M.empty := M.ext (fun x => ⟨fun hx => (heSpec x hx).elim,fun hx => (M.mem_empty x hx).elim⟩)
      exact hEq ▸ he
    · intro a b ha hb
      obtain ⟨p,hi,hs⟩ := hp a b ⟨ha,hb⟩
      have heq : p = M.upair a b := M.ext (fun x => (hs x).trans (M.mem_upair x a b).symm)
      exact heq ▸ hi
    · intro a ha
      obtain ⟨p,hi,hs⟩ := hu a ha
      have heq : p = M.union a := M.ext (fun x => (hs x).trans (M.mem_union x a).symm)
      exact heq ▸ hi
    · intro a ha
      obtain ⟨p,hi,hs⟩ := hpow a ha
      have heq : p = M.power a := M.ext (fun x => (hs x).trans (M.mem_power x a).symm)
      exact heq ▸ hi
  · intro h
    refine ⟨fun x y hx => h.transitive x y hx.1 hx.2,⟨M.empty,h.empty_in,M.mem_empty⟩,?_,?_,?_,?_,h.rank_not_self⟩
    · intro a b hab
      exact ⟨M.upair a b,h.upair_in a b hab.1 hab.2,fun x => M.mem_upair x a b⟩
    · intro a ha
      exact ⟨M.union a,h.union_in a ha,fun x => M.mem_union x a⟩
    · intro a ha
      exact ⟨M.power a,h.power_in a ha,fun x => M.mem_power x a⟩
    · intro a b hab
      exact h.subset_in a b hab.1 hab.2

theorem inductiveIn_adequate (r : U) (ρ : Val U) : (inductiveIn r).eval M.E M.pair ρ ↔ InductiveIn M r := by
  simp [inductiveIn,Formula.eval,Term.eval,put,InductiveIn]
  constructor
  · rintro ⟨a,ha,⟨e,he,hs⟩,h⟩
    have eq : e = M.empty := M.ext (fun x => ⟨fun hx => (hs x hx).elim,fun hx => (M.mem_empty x hx).elim⟩)
    exact ⟨a,ha,eq ▸ he,h⟩
  · rintro ⟨a,ha,he,h⟩
    exact ⟨a,ha,⟨M.empty,he,M.mem_empty⟩,h⟩

theorem asymmetry_adequate (ρ : Val U) : (asymmetric : Formula U).eval M.E M.pair ρ ↔
    ∀ x y, M.E x y → ¬ M.E y x := by simp [asymmetric,Formula.eval,Term.eval,put]

theorem choice_adequate (ρ : Val U) : (choice : Formula U).eval M.E M.pair ρ ↔
    HasChoiceSets M.E (fun _ => True) := by
  simp [choice,HasChoiceSets,Formula.eval,Term.eval,put]

theorem wellOrder_adequate (ρ : Val U) : (wellOrder : Formula U).eval M.E M.pair ρ ↔ AllInternalWellOrders M := by
  simp [wellOrder,AllInternalWellOrders,Recovered.Edge,Recovered.Sub,Formula.eval,Term.eval,put]

end SourceLaw

/-- Semantic source input, strictly weaker as an interface than a complete ZFC
    theory. The `seed` should be supplied by actual internal limit ranks above
    omega for the frozen construction. This structure is NOT named Con(ZFC). -/
structure SourceSeeds {U : Type u} (M : Recovered U) where
  seed : Nat → U
  actualRank : ∀ n, LimitRankSyntax.Holds M (seed n)
  rank : ∀ n, ClosedRank M (seed n)
  inductiveSet : ∀ n, InductiveIn M (seed n)
  increasing : ∀ i j, i < j → M.E (seed i) (seed j)
  choice : HasChoiceSets M.E (fun _ => True)
  wellOrder : AllInternalWellOrders M
  asymmetry : ∀ x y, M.E x y → ¬ M.E y x

end Holmes.ModelTheory
