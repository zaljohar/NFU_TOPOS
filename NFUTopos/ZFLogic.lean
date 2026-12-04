import NFUTopos.ZFCSpec
namespace NFUTopos
universe u

namespace ZFFormula

def neg (p : ZFFormula) : ZFFormula := .imp p .bot
def conj (p q : ZFFormula) : ZFFormula := (p.imp q.neg).neg
def disj (p q : ZFFormula) : ZFFormula := p.neg.imp q
def iff (p q : ZFFormula) : ZFFormula := (p.imp q).conj (q.imp p)
def ex (i : Nat) (p : ZFFormula) : ZFFormula := (.all i p.neg : ZFFormula).neg

@[simp] theorem eval_neg {U : Type u} (m : U → U → Prop) (v : Nat → U) (p : ZFFormula) :
    p.neg.eval m v ↔ ¬ p.eval m v := Iff.rfl
@[simp] theorem eval_conj {U : Type u} (m : U → U → Prop) (v : Nat → U) (p q : ZFFormula) :
    (p.conj q).eval m v ↔ p.eval m v ∧ q.eval m v := by
  classical
  change (¬ (p.eval m v → ¬ q.eval m v)) ↔ _
  constructor
  · intro h
    constructor
    · apply Classical.byContradiction
      intro hn
      exact h (fun hp => False.elim (hn hp))
    · apply Classical.byContradiction
      intro hn
      exact h (fun _ => hn)
  · intro h hn
    exact hn h.1 h.2
@[simp] theorem eval_disj {U : Type u} (m : U → U → Prop) (v : Nat → U) (p q : ZFFormula) :
    (p.disj q).eval m v ↔ p.eval m v ∨ q.eval m v := by
  classical
  change ((¬ p.eval m v) → q.eval m v) ↔ _
  constructor
  · intro h
    by_cases hp : p.eval m v
    · exact Or.inl hp
    · exact Or.inr (h hp)
  · intro h hp
    exact h.elim (fun h' => False.elim (hp h')) id
@[simp] theorem eval_iff {U : Type u} (m : U → U → Prop) (v : Nat → U) (p q : ZFFormula) :
    (p.iff q).eval m v ↔ (p.eval m v ↔ q.eval m v) := by
  rw [iff, eval_conj]
  change ((p.eval m v → q.eval m v) ∧ (q.eval m v → p.eval m v)) ↔ _
  exact ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.mp,h.mpr⟩⟩
@[simp] theorem eval_ex {U : Type u} (m : U → U → Prop) (v : Nat → U) (i : Nat) (p : ZFFormula) :
    (ex i p).eval m v ↔ ∃ x, p.eval m (update v i x) := by
  classical
  change (¬ ∀ x, ¬ p.eval m (update v i x)) ↔ _
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    exact h (fun x hx => hn ⟨x,hx⟩)
  · rintro ⟨x,hx⟩ h
    exact h x hx

/-- A finite bound on every variable name, bound or free. -/
def bound : ZFFormula → Nat
  | .eq i j | .mem i j => max i j + 1
  | .bot => 0
  | .imp p q => max p.bound q.bound
  | .all i p => max (i+1) p.bound

theorem eval_agree {U : Type u} (m : U → U → Prop) (p : ZFFormula)
    (v w : Nat → U) (h : ∀ i, i < p.bound → v i = w i) :
    p.eval m v ↔ p.eval m w := by
  induction p generalizing v w with
  | eq i j =>
    change v i = v j ↔ w i = w j
    rw [h i (by simp only [bound]; omega), h j (by simp only [bound]; omega)]
  | mem i j =>
    change m (v i) (v j) ↔ m (w i) (w j)
    rw [h i (by simp only [bound]; omega), h j (by simp only [bound]; omega)]
  | bot => exact Iff.rfl
  | imp p q ip iq =>
    have hp := ip v w (fun i hi => h i (by simp only [bound]; omega))
    have hq := iq v w (fun i hi => h i (by simp only [bound]; omega))
    change (p.eval m v → q.eval m v) ↔ (p.eval m w → q.eval m w)
    exact ⟨fun f x => hq.mp (f (hp.mpr x)), fun f x => hq.mpr (f (hp.mp x))⟩
  | all i p ih =>
    change (∀ x, p.eval m (update v i x)) ↔ (∀ x, p.eval m (update w i x))
    have hh : ∀ x, p.eval m (update v i x) ↔ p.eval m (update w i x) := by
      intro x
      apply ih
      intro j hj
      by_cases e : j = i
      · simp [update,e]
      · simp only [update,e,if_false]
        exact h j (by simp only [bound]; omega)
    exact ⟨fun f x => (hh x).mp (f x), fun f x => (hh x).mpr (f x)⟩

/-- Uniform injective renaming, including bound variables. -/
def rename (f : Nat → Nat) : ZFFormula → ZFFormula
  | .eq i j => .eq (f i) (f j)
  | .mem i j => .mem (f i) (f j)
  | .bot => .bot
  | .imp p q => .imp (rename f p) (rename f q)
  | .all i p => .all (f i) (rename f p)

theorem eval_rename {U : Type u} (m : U → U → Prop) (f : Nat → Nat)
    (hf : ∀ i j, f i = f j → i = j) (p : ZFFormula) (v : Nat → U) :
    (p.rename f).eval m v ↔ p.eval m (fun i => v (f i)) := by
  induction p generalizing v with
  | eq i j => exact Iff.rfl
  | mem i j => exact Iff.rfl
  | bot => exact Iff.rfl
  | imp p q ip iq =>
    change ((p.rename f).eval m v → (q.rename f).eval m v) ↔ _
    exact ⟨fun h x => (iq v).mp (h ((ip v).mpr x)),
      fun h x => (iq v).mpr (h ((ip v).mp x))⟩
  | all i p ih =>
    have hu : ∀ x : U, (fun j => update v (f i) x (f j)) =
        update (fun j => v (f j)) i x := by
      intro x
      funext j
      by_cases e : j = i
      · subst j; simp [update]
      · have hn : f j ≠ f i := fun h => e (hf _ _ h)
        simp [update,e,hn]
    change (∀ x, (p.rename f).eval m (update v (f i) x)) ↔ _
    constructor
    · intro h x
      have hh := (ih (update v (f i) x)).mp (h x)
      rw [hu x] at hh
      exact hh
    · intro h x
      apply (ih (update v (f i) x)).mpr
      rw [hu x]
      exact h x

end ZFFormula
end NFUTopos
