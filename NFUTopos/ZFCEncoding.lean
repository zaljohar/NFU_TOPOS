import NFUTopos.SkolemHull
import NFUTopos.ZFCFormulaSpec
namespace NFUTopos
universe u

namespace ZFCode
open ZFFormula

@[simp] theorem update_at {U : Type u} (v : Nat → U) (i : Nat) (x : U) :
    update v i x i = x := by simp [update]
@[simp] theorem update_off {U : Type u} (v : Nat → U) (i j : Nat) (x : U) (h : j ≠ i) :
    update v i x j = v j := by simp [update,h]

-- The low ten names are reserved for binders in axiom templates. Every
-- original formula name (including shadowing binders) is moved up by ten.
theorem high_inj : ∀ i j, high i = high j → i = j := by
  intro i j h; simp only [high] at h; omega
@[simp] theorem params_low_update {U : Type u} (v : Nat → U) (i : Nat) (x : U) (h : i < 10) :
    params (update v i x) = params v := by
  funext k
  have hn : high k ≠ i := by simp only [high]; omega
  exact update_off v i (high k) x hn
@[simp] theorem params_high_update {U : Type u} (v : Nat → U) (i : Nat) (x : U) :
    params (update v (high i) x) = update (params v) i x := by
  funext k
  by_cases e : k = i
  · subst k; simp [params]
  · have hh : high k ≠ high i := fun h => e (high_inj _ _ h)
    simp [params,update,e,hh]

/- Assign arbitrary parameters to high names. -/
@[simp] theorem params_extend {U : Type u} (v : Nat → U) : params (extend v) = v := by
  funext k
  simp [params,extend,high]

/- Syntactic substitution through equality, without capture. The original
    formula is injectively renamed first, including its own bound variables. -/
@[simp] theorem eval_inst1 {U : Type u} (m : U → U → Prop) (v : Nat → U)
    (p : ZFFormula) (i x : Nat) (hx : x < 10) :
    (inst1 p i x).eval m v ↔ p.eval m (update (params v) i (v x)) := by
  have hxi : x ≠ high i := by simp only [high]; omega
  have he (w : U) : (p.rename high).eval m (update v (high i) w) ↔
      p.eval m (update (params v) i w) := by
    have h := p.eval_rename m high high_inj (update v (high i) w)
    change _ ↔ p.eval m (params (update v (high i) w)) at h
    simpa only [params_high_update] using h
  change (∀ w, update v (high i) w (high i) = update v (high i) w x →
    (p.rename high).eval m (update v (high i) w)) ↔ _
  simp only [update_at,update_off v (high i) x _ hxi,he]
  exact ⟨fun h => h (v x) rfl, fun h w e => e.symm ▸ h⟩

@[simp] theorem eval_inst2 {U : Type u} (m : U → U → Prop) (v : Nat → U)
    (p : ZFFormula) (i j x y : Nat) (hij : i ≠ j) (hx : x < 10) (hy : y < 10) :
    (inst2 p i j x y).eval m v ↔
      p.eval m (update (update (params v) i (v x)) j (v y)) := by
  have hhij : high i ≠ high j := fun h => hij (high_inj _ _ h)
  have hxi : x ≠ high i := by simp only [high]; omega
  have hxj : x ≠ high j := by simp only [high]; omega
  have hyi : y ≠ high i := by simp only [high]; omega
  have hyj : y ≠ high j := by simp only [high]; omega
  have he (u w : U) : (p.rename high).eval m (update (update v (high i) u) (high j) w) ↔
      p.eval m (update (update (params v) i u) j w) := by
    have h := p.eval_rename m high high_inj (update (update v (high i) u) (high j) w)
    change _ ↔ p.eval m (params (update (update v (high i) u) (high j) w)) at h
    simpa only [params_high_update] using h
  change (∀ u w, update (update v (high i) u) (high j) w (high i) =
      update (update v (high i) u) (high j) w x →
      update (update v (high i) u) (high j) w (high j) =
      update (update v (high i) u) (high j) w y →
      (p.rename high).eval m (update (update v (high i) u) (high j) w)) ↔ _
  simp only [update_at,update_off _ _ _ _ hhij,update_off _ _ _ _ hxi,
    update_off _ _ _ _ hxj,update_off _ _ _ _ hyi,update_off _ _ _ _ hyj,he]
  constructor
  · intro h; exact h (v x) (v y) rfl rfl
  · intro h u w hu hw
    subst u; subst w; exact h

-- First-order formulas for the exact fields of the frozen ZFCAxioms.
/- Formulas are satisfied under every valuation. The only open formulas are
    schema instances, whose high free names stand for arbitrary parameters. -/
-- Small, explicit evaluator lemmas keep simplification from unfolding a
-- schema's arbitrary formula p, or the low/high valuation infrastructure.
@[simp] theorem eval_eq {U : Type u} (m : U → U → Prop) (v : Nat → U) (i j : Nat) :
    (ZFFormula.eq i j).eval m v ↔ v i = v j := Iff.rfl
@[simp] theorem eval_mem {U : Type u} (m : U → U → Prop) (v : Nat → U) (i j : Nat) :
    (ZFFormula.mem i j).eval m v ↔ m (v i) (v j) := Iff.rfl
@[simp] theorem eval_all {U : Type u} (m : U → U → Prop) (v : Nat → U) (i : Nat) (p : ZFFormula) :
    (ZFFormula.all i p).eval m v ↔ ∀ x, p.eval m (update v i x) := Iff.rfl
@[simp] theorem eval_imp {U : Type u} (m : U → U → Prop) (v : Nat → U) (p q : ZFFormula) :
    (ZFFormula.imp p q).eval m v ↔ (p.eval m v → q.eval m v) := Iff.rfl

/- Frozen semantic ZFC implies satisfaction of the explicitly encoded
    first-order axiom formulas, including *every* separation and replacement
    instance. -/
theorem models_of_axioms {U : Type u} {m : U → U → Prop} (h : ZFCAxioms m) : Models m := by
  intro p hp v
  cases hp with
  | ext => simpa [extensionality] using h.extensionality
  | empty => simpa [ZFCode.empty] using h.empty
  | pair => simpa [pairing] using h.pairing
  | union => simpa [ZFCode.union] using h.union
  | power => simpa [ZFCode.power] using h.power
  | infinity => simpa [ZFCode.infinity] using h.infinity
  | foundation => simpa [ZFCode.foundation] using h.foundation
  | choice => simpa [ZFCode.choice] using h.choice
  | sep p i => simpa [separation] using h.separation p (params v) i
  | repl p i j hij => simpa [replacement,hij] using (fun a => h.replacement p (params v) i j a hij)

/- Conversely, no source-theory axiom is lost in the formula encoding. -/
theorem axioms_of_models {U : Type u} {m : U → U → Prop} (hn : Nonempty U) (h : Models m) :
    ZFCAxioms m := by
  classical
  let v : Nat → U := fun _ => Classical.choice hn
  refine ⟨hn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [extensionality] using h _ .ext v
  · simpa [ZFCode.empty] using h _ .empty v
  · simpa [pairing] using h _ .pair v
  · simpa [ZFCode.union] using h _ .union v
  · simpa [ZFCode.power] using h _ .power v
  · simpa [ZFCode.infinity] using h _ .infinity v
  · simpa [ZFCode.foundation] using h _ .foundation v
  · intro p w i
    simpa [separation] using h _ (.sep p i) (extend w)
  · intro p w i j a hij
    have hh := h _ (.repl p i j hij) (extend w)
    simp [replacement,hij] at hh
    exact hh a
  · simpa [ZFCode.choice] using h _ .choice v

end ZFCode

namespace EMData
variable {W : Type u} (M : EMData W)

/- The Skolem hull is an actual ZFC model, not just an atomic substructure,
    if the ambient model satisfies the frozen ZFC specification. -/
theorem hull_zfc (h : ZFCAxioms M.mem) : ZFCAxioms M.hmem := by
  apply ZFCode.axioms_of_models (inferInstance : Nonempty M.Hull)
  intro p hp v
  exact (M.elementary p v).mpr (ZFCode.models_of_axioms h p hp (fun k => (v k).val))

end EMData
end NFUTopos
