import NFUTopos.ETCSBridge
import NFUTopos.DeductiveEncoding

namespace NFUTopos.ETCSBridge
open Deductive.TargetCode (finiteTy finite_certificate)
universe u

private theorem finiteTy_ge (xs : List Int) (i : Nat) :
    -(xs.map Int.natAbs).sum ≤ finiteTy xs i := by
  induction xs generalizing i with
  | nil => simp [finiteTy]
  | cons x xs ih =>
    cases i with
    | zero =>
      simp [finiteTy]
      omega
    | succ i =>
      simpa [finiteTy] using (show -((x.natAbs : Int) + (xs.map Int.natAbs).sum) ≤
        finiteTy xs i by have := ih i; omega)

private theorem level_shift (d : Nat → Int) (c : Int) (a : Term) :
    a.level (fun i => d i + c) = a.level d + c := by
  induction a with
  | var => rfl
  | pair a b ha hb => exact ha

private theorem typed_shift (d : Nat → Int) (c : Int) (a : Term) :
    a.wellTyped d → a.wellTyped (fun i => d i + c) := by
  induction a with
  | var => exact id
  | pair a b ha hb =>
    rintro ⟨h₁,h₂,e⟩
    exact ⟨ha h₁,hb h₂,by simp only [level_shift,e]⟩

private theorem strat_shift (d : Nat → Int) (c : Int) (p : Formula) :
    p.stratified d → p.stratified (fun i => d i + c) := by
  induction p with
  | eq a b | mem a b =>
    rintro ⟨ha,hb,e⟩
    exact ⟨typed_shift d c a ha,typed_shift d c b hb,by simp only [level_shift]; omega⟩
  | isSet a => exact typed_shift d c a
  | bot => exact id
  | imp p q hp hq => exact fun h => ⟨hp h.1,hq h.2⟩
  | all i p hp => exact hp

theorem natural_stratification (p : Formula) (t : Nat → Int) (h : p.stratified t) :
    ∃ d : Nat → Nat, p.stratified (fun i => (d i : Int)) := by
  obtain ⟨xs,hxs⟩ := finite_certificate p t h
  let c : Int := (xs.map Int.natAbs).sum
  refine ⟨fun i => (finiteTy xs i + c).toNat,?_⟩
  have he : (fun i => ((finiteTy xs i + c).toNat : Int)) = fun i => finiteTy xs i + c := by
    funext i
    apply Int.toNat_of_nonneg
    have h := finiteTy_ge xs i
    omega
  rw [he]
  exact strat_shift _ c p hxs

section
variable {U : Type u} (d : Nat → Nat)

@[reducible] private def levelNat : Term → Nat
  | .var i => d i
  | .pair a _ => levelNat a

private theorem levelNat_eq (a : Term) :
    (levelNat d a : Int) = a.level (fun i => (d i : Int)) := by
  induction a with
  | var => rfl
  | pair a b ha hb => exact ha

private def castTerm {n k : Nat} (e : n = k) (a : NFUETCS.Term U n) : NFUETCS.Term U k :=
  e ▸ a

@[simp] private theorem eval_castTerm {n k : Nat} (e : n = k)
    (a : NFUETCS.Term U n) (L : NFUETCS.Lang U) (v : NFUETCS.Val U) :
    (castTerm e a).eval L v = a.eval L v := by
  cases e
  rfl

private def raiseTerm (a : Term) (h : a.wellTyped (fun i => (d i : Int))) :
    NFUETCS.Term U (levelNat d a) :=
  match a with
  | .var i => .var i
  | .pair a b => .pair (raiseTerm a h.1) (castTerm
      (by have e := h.2.2; rw [← levelNat_eq d a, ← levelNat_eq d b] at e; change levelNat d b = levelNat d a; omega)
      (raiseTerm b h.2.1))

private theorem raiseTerm_eval (N : Signature U) (v : NFUETCS.Val U)
    (a : Term) (h : a.wellTyped (fun i => (d i : Int))) :
    (raiseTerm d a h).eval (lang N) v = a.eval N (fun i => v (d i) i) := by
  induction a with
  | var i => simp [raiseTerm, levelNat, NFUETCS.Term.eval, Term.eval]
  | pair a b ha hb =>
    simp only [raiseTerm, levelNat]
    simp only [NFUETCS.Term.eval, Term.eval, eval_castTerm, ha, hb]
    rfl

private def raise (p : Formula) (h : p.stratified (fun i => (d i : Int))) :
    NFUETCS.Formula U :=
  match p with
  | .eq a b => .equal (raiseTerm d a h.1) (castTerm
      (by have e := h.2.2; rw [← levelNat_eq d a, ← levelNat_eq d b] at e; omega)
      (raiseTerm d b h.2.1))
  | .mem a b => .member (raiseTerm d a h.1) (castTerm
      (by have e := h.2.2; rw [← levelNat_eq d a, ← levelNat_eq d b] at e; omega)
      (raiseTerm d b h.2.1))
  | .isSet a => .seth (raiseTerm d a h)
  | .bot => .bot
  | .imp p q => .impl (raise p h.1) (raise q h.2)
  | .all i p => .forallE (d i) i (raise p h)

/-- The old NFU schema is covered by the typed vocabulary for every
valuation and every quantifier depth. This direction needs no parameters. -/
theorem typed_formula_covers (N : Signature U) (p : Formula)
    (h : p.stratified (fun i => (d i : Int))) :
    ∃ q : NFUETCS.Formula U, ∀ v : NFUETCS.Val U,
      q.eval (lang N) v ↔ p.eval N (fun i => v (d i) i) := by
  refine ⟨raise d p h,?_⟩
  intro v
  induction p generalizing v with
  | eq a b | mem a b =>
    simp only [raise, NFUETCS.Formula.eval, Formula.eval, eval_castTerm, raiseTerm_eval] <;> rfl
  | isSet a =>
    change a.wellTyped (fun i => (d i : Int)) at h
    change N.isSet ((raiseTerm d a h).eval (lang N) v) ↔ _
    rw [raiseTerm_eval]
    rfl
  | bot => rfl
  | imp p q hp hq => simp [raise, NFUETCS.Formula.eval, Formula.eval, hp,hq]
  | all i p hp =>
    have he (x : U) : (fun j => NFUETCS.put v (d i) i x (d j) j) =
        update (fun j => v (d j) j) i x := by
      funext j
      by_cases hj : j = i <;> simp [NFUETCS.put,update,hj]
    simp only [raise, NFUETCS.Formula.eval, Formula.eval]
    exact forall_congr' (fun x => (hp h _).trans (by rw [he x]))

end

theorem frozen_formula_covers {U : Type u} (N : Signature U) (p : Formula)
    (t : Nat → Int) (h : p.stratified t) :
    ∃ (d : Nat → Nat) (q : NFUETCS.Formula U), ∀ v : NFUETCS.Val U,
      q.eval (lang N) v ↔ p.eval N (fun i => v (d i) i) := by
  obtain ⟨d,hd⟩ := natural_stratification p t h
  obtain ⟨q,hq⟩ := typed_formula_covers d N p hd
  exact ⟨d,q,hq⟩

end NFUTopos.ETCSBridge
