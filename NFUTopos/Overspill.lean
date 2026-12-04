import NFUTopos.RankCut
namespace NFUTopos
universe u v

/-- Arithmetic data for the internal natural numbers of the intended source
    model. `least_bound` is an instance of internal least-number induction,
    not overspill. It must be derived from the source model's omega and
    separation; this interface does not assert existence from ZFC. -/
structure OmegaCutData (U : Type u) (I : Type v) where
  internal : (U → Prop) → Prop
  std : Nat → I
  le : I → I → Prop
  lt : I → I → Prop
  stage : I → U → Prop
  mono : ∀ i j, le i j → ∀ x, stage i x → stage j x
  large : I
  large_ge : ∀ n, le (std n) large
  nonstandard_ge : ∀ k, (∀ n, k ≠ std n) → ∀ n, le (std n) k
  pred : ∀ k, k ≠ std 0 → ∃ l, lt l k ∧ ∀ n, l = std n → k = std (n+1)
  least_bound : ∀ X, internal X →
    (∃ k, ∀ x, X x → stage k x) →
    ∃ k, (∀ x, X x → stage k x) ∧ ∀ l, lt l k → ¬ (∀ x, X x → stage l x)

namespace OmegaCutData
variable {U : Type u} {I : Type v} (O : OmegaCutData U I)

theorem overspill (X : U → Prop) (hX : O.internal X)
    (hstd : ∀ n, ∃ x, X x ∧ ¬ O.stage (O.std n) x) :
    ∃ k, (∀ n, O.le (O.std n) k) ∧ ∃ x, X x ∧ ¬ O.stage k x := by
  classical
  by_cases hb : ∃ x, X x ∧ ¬ O.stage O.large x
  · exact ⟨O.large,O.large_ge,hb⟩
  have hlarge : ∀ x, X x → O.stage O.large x := by
    intro x hx
    apply Classical.byContradiction
    intro hn
    exact hb ⟨x,hx,hn⟩
  obtain ⟨k,hk,hmin⟩ := O.least_bound X hX ⟨O.large,hlarge⟩
  have hns : ∀ n, k ≠ O.std n := by
    intro n e
    obtain ⟨x,hx,hn⟩ := hstd n
    exact hn (e ▸ hk x hx)
  obtain ⟨l,hl,hpred⟩ := O.pred k (hns 0)
  have hlns : ∀ n, l ≠ O.std n := by
    intro n e
    exact hns (n+1) (hpred n e)
  have hbad : ∃ x, X x ∧ ¬ O.stage l x := by
    apply Classical.byContradiction
    intro hn
    apply hmin l hl
    intro x hx
    apply Classical.byContradiction
    intro hs
    exact hn ⟨x,hx,hs⟩
  exact ⟨l,O.nonstandard_ge l hlns,hbad⟩

def rankCut : RankCut U I :=
  ⟨O.internal,O.std,O.le,O.stage,O.mono,O.overspill⟩

end OmegaCutData
end NFUTopos
