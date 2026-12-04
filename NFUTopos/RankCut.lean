import NFUTopos.Specification
namespace NFUTopos
universe u v

/-- Abstract overspill interface. In the intended model I is omega^M and
    std n is the numeral of the external natural number n. Overspill here
    is an explicit hypothesis, not a theorem of ZFC formalized in this file. -/
structure RankCut (U : Type u) (I : Type v) where
  internal : (U → Prop) → Prop
  std : Nat → I
  le : I → I → Prop
  stage : I → U → Prop
  mono : ∀ i j, le i j → ∀ x, stage i x → stage j x
  overspill : ∀ X : U → Prop, internal X →
    (∀ n : Nat, ∃ x, X x ∧ ¬ stage (std n) x) →
    ∃ k, (∀ n : Nat, le (std n) k) ∧ ∃ x, X x ∧ ¬ stage k x

namespace RankCut
variable {U : Type u} {I : Type v} (C : RankCut U I)

def domain (x : U) : Prop := ∃ n : Nat, C.stage (C.std n) x

def Bounded (X : U → Prop) : Prop := ∃ n : Nat, ∀ x, X x → C.stage (C.std n) x

theorem bounded_of_internal (X : U → Prop) (hX : C.internal X)
    (hD : ∀ x, X x → C.domain x) : C.Bounded X := by
  classical
  apply Classical.byContradiction
  intro h
  have hbad : ∀ n : Nat, ∃ x, X x ∧ ¬ C.stage (C.std n) x := by
    intro n
    apply Classical.byContradiction
    intro hn
    apply h
    refine ⟨n, ?_⟩
    intro x hx
    apply Classical.byContradiction
    intro hs
    exact hn ⟨x, hx, hs⟩
  obtain ⟨k, hk, x, hx, hnot⟩ := C.overspill X hX hbad
  obtain ⟨n, hn⟩ := hD x hx
  exact hnot (C.mono (C.std n) k (hk n) x hn)

theorem domain_not_internal
    (hstrict : ∀ n : Nat, ∃ x, C.domain x ∧ ¬ C.stage (C.std n) x) :
    ¬ C.internal C.domain := by
  intro h
  obtain ⟨n, hn⟩ := C.bounded_of_internal C.domain h (fun _ hx => hx)
  obtain ⟨x, hx, hnot⟩ := hstrict n
  exact hnot (hn x hx)

end RankCut
end NFUTopos
