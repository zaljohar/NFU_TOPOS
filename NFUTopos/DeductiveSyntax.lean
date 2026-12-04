import NFUTopos.DeductiveSpec
import Mathlib.Tactic.Tauto

namespace NFUTopos.Deductive
universe u

/- A single recursive first-order syntax for both theories. Parameter constants
   are distinct from named bound variables. The ZFC fragment uses no pairing,
   sethood or F symbols. Parameters are auxiliary names in the proof calculus,
   not additional axioms of either theory. -/
namespace T

theorem eval_inst {U : Type u} (I : Interpretation U) (v c : Nat → U)
    (i k : Nat) (t : T) :
    (t.inst i k).eval I v c = t.eval I (update v i (c k)) c := by
  induction t with
  | var j => by_cases h : j = i <;> simp [inst,eval,update,h]
  | par j => rfl
  | pair a b ha hb => simp [inst,eval,ha,hb]

theorem eval_agree {U : Type u} (I : Interpretation U) (v w c d : Nat → U)
    (t : T) (hv : ∀ i, i < t.vb → v i = w i)
    (hc : ∀ i, i < t.pb → c i = d i) : t.eval I v c = t.eval I w d := by
  induction t with
  | var i => exact hv i (by simp [vb])
  | par i => exact hc i (by simp [pb])
  | pair a b ha hb =>
    simp only [eval]
    rw [ha (fun i hi => hv i (by simp only [vb]; omega))
      (fun i hi => hc i (by simp only [pb]; omega)),
      hb (fun i hi => hv i (by simp only [vb]; omega))
      (fun i hi => hc i (by simp only [pb]; omega))]

end T

namespace P

@[simp] theorem eval_neg {U : Type u} (I : Interpretation U) (v c : Nat → U) (p : P) :
    p.neg.eval I v c ↔ ¬ p.eval I v c := Iff.rfl
@[simp] theorem eval_conj {U : Type u} (I : Interpretation U) (v c : Nat → U) (p q : P) :
    (p.conj q).eval I v c ↔ p.eval I v c ∧ q.eval I v c := by
  classical
  change (¬ (p.eval I v c → ¬ q.eval I v c)) ↔ _
  tauto
@[simp] theorem eval_disj {U : Type u} (I : Interpretation U) (v c : Nat → U) (p q : P) :
    (p.disj q).eval I v c ↔ p.eval I v c ∨ q.eval I v c := by
  classical
  change ((¬ p.eval I v c) → q.eval I v c) ↔ _
  tauto
@[simp] theorem eval_iff {U : Type u} (I : Interpretation U) (v c : Nat → U) (p q : P) :
    (p.iff q).eval I v c ↔ (p.eval I v c ↔ q.eval I v c) := by
  rw [iff,eval_conj]; change (_ → _) ∧ (_ → _) ↔ _; tauto
@[simp] theorem eval_ex {U : Type u} (I : Interpretation U) (v c : Nat → U) (i : Nat) (p : P) :
    (p.ex i).eval I v c ↔ ∃ x, p.eval I (update v i x) c := by
  classical
  change (¬ ∀ x, ¬ p.eval I (update v i x) c) ↔ _
  exact ⟨fun h => Classical.byContradiction (fun hn => h (fun x hx => hn ⟨x,hx⟩)),
    fun ⟨x,hx⟩ h => h x hx⟩

theorem update_shadow {U : Type u} (v : Nat → U) (i : Nat) (x y : U) :
    update (update v i x) i y = update v i y := by
  funext j; by_cases h : j=i <;> simp [update,h]
theorem update_comm {U : Type u} (v : Nat → U) (i j : Nat) (x y : U) (h : i ≠ j) :
    update (update v i x) j y = update (update v j y) i x := by
  funext k; by_cases hi : k=i <;> by_cases hj : k=j <;> simp_all [update]

theorem eval_inst {U : Type u} (I : Interpretation U) (v c : Nat → U)
    (i k : Nat) (p : P) :
    (p.inst i k).eval I v c ↔ p.eval I (update v i (c k)) c := by
  induction p generalizing v with
  | eq a b => simp [inst,eval,T.eval_inst]
  | mem a b => simp [inst,eval,T.eval_inst]
  | code a b => simp [inst,eval,T.eval_inst]
  | isSet a => simp [inst,eval,T.eval_inst]
  | bot => rfl
  | imp a b ha hb => simp [inst,eval,ha,hb]
  | all j a ha =>
    by_cases h : j=i
    · subst j; simp [inst,eval,update_shadow]
    · simp only [inst,h,if_false,eval,ha]
      have h' : i ≠ j := Ne.symm h
      simp only [update_comm v j i _ _ h]

theorem eval_agree {U : Type u} (I : Interpretation U) (v w c d : Nat → U)
    (p : P) (hv : ∀ i, i < p.vb → v i = w i)
    (hc : ∀ i, i < p.pb → c i = d i) : p.eval I v c ↔ p.eval I w d := by
  induction p generalizing v w with
  | eq a b =>
    simp only [eval]; rw [a.eval_agree I v w c d (fun i hi => hv i (by simp only [vb]; omega))
      (fun i hi => hc i (by simp only [pb]; omega)), b.eval_agree I v w c d
      (fun i hi => hv i (by simp only [vb]; omega)) (fun i hi => hc i (by simp only [pb]; omega))]
  | mem a b =>
    simp only [eval]; rw [a.eval_agree I v w c d (fun i hi => hv i (by simp only [vb]; omega))
      (fun i hi => hc i (by simp only [pb]; omega)), b.eval_agree I v w c d
      (fun i hi => hv i (by simp only [vb]; omega)) (fun i hi => hc i (by simp only [pb]; omega))]
  | code a b =>
    simp only [eval]; rw [a.eval_agree I v w c d (fun i hi => hv i (by simp only [vb]; omega))
      (fun i hi => hc i (by simp only [pb]; omega)), b.eval_agree I v w c d
      (fun i hi => hv i (by simp only [vb]; omega)) (fun i hi => hc i (by simp only [pb]; omega))]
  | isSet a => simp only [eval]; rw [a.eval_agree I v w c d hv hc]
  | bot => rfl
  | imp a b ha hb =>
    simp only [eval,ha v w (fun i hi => hv i (by simp only [vb]; omega))
      (fun i hi => hc i (by simp only [pb]; omega)), hb v w
      (fun i hi => hv i (by simp only [vb]; omega)) (fun i hi => hc i (by simp only [pb]; omega))]
  | all j a ha =>
    simp only [eval]
    apply forall_congr'
    intro x
    apply ha
    · intro i hi; by_cases h : i=j
      · simp [update,h]
      · simp only [update,h,if_false]; exact hv i (by simp only [vb]; omega)
    · exact hc

/- Universal closure is equivalent to truth under every original assignment. -/
theorem allMany_of_all {U : Type u} (I : Interpretation U) (c : Nat → U)
    (is : List Nat) (p : P) (h : ∀ v, p.eval I v c) (v : Nat → U) :
    (allMany is p).eval I v c := by
  induction is generalizing v with
  | nil => exact h v
  | cons i is ih => exact fun x => ih (update v i x)

theorem specialize_exact {U : Type u} (I : Interpretation U) (c : Nat → U)
    (is : List Nat) (p : P) (v w : Nat → U)
    (h : (allMany is p).eval I v c) :
    p.eval I (fun i => if i ∈ is then w i else v i) c := by
  induction is generalizing v with
  | nil => simpa [allMany] using h
  | cons i is ih =>
    have hh := ih (update v i (w i)) (h (w i))
    have he : (fun k => if k ∈ is then w k else update v i (w i) k) =
        (fun k => if k ∈ i :: is then w k else v k) := by
      funext k
      by_cases hk : k ∈ is <;> by_cases e : k = i <;> simp_all [update]
    rw [he] at hh
    exact hh

theorem eval_close {U : Type u} (I : Interpretation U) (c v : Nat → U) (p : P) :
    p.close.eval I v c ↔ ∀ w, p.eval I w c := by
  constructor
  · intro h w
    have hh := specialize_exact I c (List.range p.vb) p v w h
    apply (p.eval_agree I _ w c c (fun i hi => by simp [List.mem_range,hi])
      (fun _ _ => rfl)).mp hh
  · intro h; exact allMany_of_all I c _ p h v

end P
end NFUTopos.Deductive
