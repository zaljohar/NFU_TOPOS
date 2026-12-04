import NFUTopos.HenkinSaturation

namespace NFUTopos.Deductive

/- Ground free variables by auxiliary parameter names. The option-valued
   environment leaves bound variables untouched. A quantifier resets exactly
   its bound name, including in formulas with shadowing binders. -/
namespace T

def ground (w : Nat → Option Nat) : T → T
  | .var j => match w j with | none => .var j | some k => .par k
  | .par j => .par j
  | .pair a b => .pair (a.ground w) (b.ground w)

theorem ground_inst (w : Nat → Option Nat) (i k : Nat) (t : T) :
    (t.ground (update w i none)).inst i k = t.ground (update w i (some k)) := by
  induction t with
  | var j =>
    by_cases h : j = i
    · subst j; simp [ground,inst,update]
    · cases hw : w j <;> simp [ground,inst,update,h,hw]
  | par j => rfl
  | pair a b ha hb => simp [ground,inst,ha,hb]

theorem ground_self (w : Nat → Option Nat) (t : T)
    (h : ∀ j, j < t.vb → w j = none) : t.ground w = t := by
  induction t with
  | var j => simp [ground,h j (by simp [vb])]
  | par j => rfl
  | pair a b ha hb =>
    simp only [ground]
    rw [ha (fun j hj => h j (by simp only [vb]; omega)),
      hb (fun j hj => h j (by simp only [vb]; omega))]
end T

namespace P

def ground (w : Nat → Option Nat) : P → P
  | .eq a b => .eq (a.ground w) (b.ground w)
  | .mem a b => .mem (a.ground w) (b.ground w)
  | .isSet a => .isSet (a.ground w)
  | .code a b => .code (a.ground w) (b.ground w)
  | .bot => .bot
  | .imp a b => .imp (a.ground w) (b.ground w)
  | .all i a => .all i (a.ground (update w i none))

theorem ground_inst (w : Nat → Option Nat) (i k : Nat) (p : P) :
    (p.ground (update w i none)).inst i k = p.ground (update w i (some k)) := by
  induction p generalizing w with
  | eq a b => simp [ground,inst,T.ground_inst]
  | mem a b => simp [ground,inst,T.ground_inst]
  | isSet a => simp [ground,inst,T.ground_inst]
  | code a b => simp [ground,inst,T.ground_inst]
  | bot => rfl
  | imp a b ha hb => simp [ground,inst,ha,hb]
  | all j a ha =>
    by_cases h : j=i
    · subst j; simp [ground,inst,update_shadow]
    · simp only [ground,inst,h,if_false]
      rw [update_comm w i j none none (Ne.symm h),ha,
        update_comm w j i none (some k) h]

theorem ground_self (w : Nat → Option Nat) (p : P)
    (h : ∀ j, j < p.vb → w j = none) : p.ground w = p := by
  induction p generalizing w with
  | eq a b =>
    simp only [ground]; rw [a.ground_self w (fun j hj => h j (by simp only [vb]; omega)),
      b.ground_self w (fun j hj => h j (by simp only [vb]; omega))]
  | mem a b =>
    simp only [ground]; rw [a.ground_self w (fun j hj => h j (by simp only [vb]; omega)),
      b.ground_self w (fun j hj => h j (by simp only [vb]; omega))]
  | isSet a => simp [ground,a.ground_self w h]
  | code a b =>
    simp only [ground]; rw [a.ground_self w (fun j hj => h j (by simp only [vb]; omega)),
      b.ground_self w (fun j hj => h j (by simp only [vb]; omega))]
  | bot => rfl
  | imp a b ha hb =>
    simp only [ground]; rw [ha w (fun j hj => h j (by simp only [vb]; omega)),
      hb w (fun j hj => h j (by simp only [vb]; omega))]
  | all i a ha =>
    simp only [ground]
    rw [ha (update w i none)]
    intro j hj
    by_cases he : j=i
    · simp [update,he]
    · simp only [update,he,if_false]; exact h j (by simp only [vb]; omega)

theorem ground_allMany (w : Nat → Option Nat) (is : List Nat) (p : P) :
    (allMany is p).ground w = allMany is (p.ground (fun j => if j ∈ is then none else w j)) := by
  induction is generalizing w with
  | nil => simp [allMany]
  | cons i is ih =>
    change P.all i ((allMany is p).ground (update w i none)) = _
    rw [ih]
    have he : (fun j => if j ∈ is then none else update w i none j) =
        (fun j => if j ∈ i :: is then none else w j) := by
      funext j; by_cases h : j ∈ is <;> by_cases e : j=i <;> simp_all [update]
    rw [he]; rfl

theorem ground_close (w : Nat → Option Nat) (p : P) : p.close.ground w = p.close := by
  unfold close
  rw [ground_allMany,ground_self]
  intro j hj; simp [List.mem_range,hj]

end P
end NFUTopos.Deductive
