import NFUTopos.ZFCEncoding
namespace NFUTopos
universe u v

/-- Boolean-valued truth modulo a proper ultrafilter. This is an intermediate
    interface; the Mathlib bridge constructs it using the ultrafilter lemma. -/
structure UltraLarge (I : Type v) where
  large : (I → Prop) → Prop
  truth : large (fun _ => True)
  falsity : ¬ large (fun _ => False)
  mono : ∀ {P Q}, large P → (∀ i, P i → Q i) → large Q
  conj : ∀ {P Q}, large P → large Q → large (fun i => P i ∧ Q i)
  neg : ∀ P, large (fun i => ¬ P i) ↔ ¬ large P
  implication : ∀ P Q, large (fun i => P i → Q i) ↔ (large P → large Q)

namespace UltraLarge
variable {I : Type v} (L : UltraLarge I)

theorem all_large {P : I → Prop} (h : ∀ i, P i) : L.large P :=
  L.mono L.truth (fun i _ => h i)
theorem congr {P Q : I → Prop} (h : ∀ i, P i ↔ Q i) : L.large P ↔ L.large Q :=
  ⟨fun hP => L.mono hP (fun i => (h i).mp), fun hQ => L.mono hQ (fun i => (h i).mpr)⟩

/-- Finite conjunction, with no countable-completeness assumption. -/
theorem fin_conj (n : Nat) (P : Fin n → I → Prop) (h : ∀ j, L.large (P j)) :
    L.large (fun i => ∀ j, P j i) := by
  induction n with
  | zero => exact L.all_large (fun _ j => False.elim (Nat.not_lt_zero _ j.isLt))
  | succ n ih =>
    let f (j : Fin n) : Fin (n+1) := ⟨j.val,by omega⟩
    let last : Fin (n+1) := ⟨n,by omega⟩
    have hsmall := ih (fun j => P (f j)) (fun j => h (f j))
    apply L.mono (L.conj hsmall (h last))
    intro i hi j
    by_cases hj : j.val < n
    · have he : f ⟨j.val,hj⟩ = j := Fin.ext rfl
      rw [← he]
      exact hi.1 ⟨j.val,hj⟩
    · have he : j = last := Fin.ext (by dsimp [last]; omega)
      rw [he]
      exact hi.2

variable (W : Type u)
def equivalent (f g : I → W) : Prop := L.large (fun i => f i = g i)
def setoid : Setoid (I → W) where
  r := L.equivalent W
  iseqv := ⟨fun f => L.all_large (fun _ => rfl),
    fun h => L.mono h (fun _ e => e.symm),
    fun h h' => L.mono (L.conj h h') (fun _ e => e.1.trans e.2)⟩
def UP : Type (max u v) := Quotient (L.setoid W)
def ofFun (f : I → W) : L.UP W := Quotient.mk _ f

theorem ofFun_eq (f g : I → W) : L.ofFun W f = L.ofFun W g ↔ L.equivalent W f g :=
  ⟨Quotient.exact, @Quotient.sound _ (L.setoid W) f g⟩

noncomputable def repr (a : L.UP W) : I → W := Classical.choose (Quotient.exists_rep a)
theorem repr_spec (a : L.UP W) : L.ofFun W (L.repr W a) = a :=
  Classical.choose_spec (Quotient.exists_rep a)
theorem repr_equiv (f : I → W) : L.equivalent W (L.repr W (L.ofFun W f)) f :=
  (L.ofFun_eq W _ _).mp (L.repr_spec W (L.ofFun W f))

noncomputable def mem (m : I → W → W → Prop) (a b : L.UP W) : Prop :=
  L.large (fun i => m i (L.repr W a i) (L.repr W b i))

theorem mem_ofFun (m : I → W → W → Prop) (f g : I → W) :
    L.mem W m (L.ofFun W f) (L.ofFun W g) ↔ L.large (fun i => m i (f i) (g i)) := by
  have he := L.conj (L.repr_equiv W f) (L.repr_equiv W g)
  change L.large (fun i => m i (L.repr W (L.ofFun W f) i) (L.repr W (L.ofFun W g) i)) ↔ _
  constructor
  · intro h
    apply L.mono (L.conj he h)
    intro i hi
    simpa only [hi.1.1,hi.1.2] using hi.2
  · intro h
    apply L.mono (L.conj he h)
    intro i hi
    rw [hi.1.1,hi.1.2]
    exact hi.2

theorem valuation_update (v : Nat → I → W) (j : Nat) (f : I → W) :
    (fun k => L.ofFun W (update v j f k)) = update (fun k => L.ofFun W (v k)) j (L.ofFun W f) := by
  funext k
  by_cases h : k = j <;> simp [update,h]
theorem point_update (v : Nat → I → W) (j : Nat) (f : I → W) (i : I) :
    (fun k => update v j f k i) = update (fun k => v k i) j (f i) := by
  funext k
  by_cases h : k = j <;> simp [update,h]

/-- Łoś's theorem for the exact frozen pure ZF syntax. The quantified case
    uses pointwise witness choice, not any external well-foundedness of M. -/
theorem los (m : I → W → W → Prop) (z : W) (p : ZFFormula) (v : Nat → I → W) :
    p.eval (L.mem W m) (fun k => L.ofFun W (v k)) ↔
      L.large (fun i => p.eval (m i) (fun k => v k i)) := by
  classical
  induction p generalizing v with
  | eq i j => exact L.ofFun_eq W (v i) (v j)
  | mem i j => exact L.mem_ofFun W m (v i) (v j)
  | bot => exact ⟨False.elim,fun h => L.falsity h⟩
  | imp p q ip iq =>
    change (p.eval (L.mem W m) _ → q.eval (L.mem W m) _) ↔ _
    rw [ip v,iq v]
    exact (L.implication _ _).symm
  | all j p ih =>
    change (∀ a : L.UP W, p.eval (L.mem W m) (update (fun k => L.ofFun W (v k)) j a)) ↔
      L.large (fun i => ∀ a : W, p.eval (m i) (update (fun k => v k i) j a))
    have inst (f : I → W) : p.eval (L.mem W m) (update (fun k => L.ofFun W (v k)) j (L.ofFun W f)) ↔
      L.large (fun i => p.eval (m i) (update (fun k => v k i) j (f i))) := by
      have hh := ih (update v j f)
      rw [L.valuation_update W v j f] at hh
      exact hh.trans (L.congr (fun i => by rw [point_update W v j f i]))
    constructor
    · intro h
      apply Classical.byContradiction
      intro hn
      have hbad := (L.neg _).mpr hn
      let f (i : I) : W := if he : ∃ a, ¬ p.eval (m i) (update (fun k => v k i) j a)
        then Classical.choose he else z
      have hgood := (inst f).mp (h (L.ofFun W f))
      apply L.falsity
      apply L.mono (L.conj hbad hgood)
      intro i hi
      have hex : ∃ a, ¬ p.eval (m i) (update (fun k => v k i) j a) := by
        apply Classical.byContradiction
        intro hh
        apply hi.1
        intro a
        apply Classical.byContradiction
        intro ha
        exact hh ⟨a,ha⟩
      have hh : ¬ p.eval (m i) (update (fun k => v k i) j (f i)) := by
        simpa only [f,dif_pos hex] using Classical.choose_spec hex
      exact hh hi.2
    · intro h a
      rw [← L.repr_spec W a]
      apply (inst (L.repr W a)).mpr
      exact L.mono h (fun i hi => hi (L.repr W a i))

/-- Preservation of ZFC uses its exact first-order encoding; it does not
    assume that every external subset belongs to the source model. -/
theorem zfc (m : I → W → W → Prop) (z : W) (h : ∀ i, ZFCAxioms (m i)) :
    ZFCAxioms (L.mem W m) := by
  apply ZFCode.axioms_of_models ⟨L.ofFun W (fun _ => z)⟩
  intro p hp v
  let w (k : Nat) := L.repr W (v k)
  have hval : (fun k => L.ofFun W (w k)) = v := funext (fun k => L.repr_spec W (v k))
  rw [← hval]
  apply (L.los W m z p w).mpr
  exact L.all_large (fun i => ZFCode.models_of_axioms (h i) p hp (fun k => w k i))

/-- Lift a finite-arity operation, and prove its evaluation on classes. -/
noncomputable def liftOp {n : Nat} (f : I → (Fin n → W) → W) (a : Fin n → L.UP W) : L.UP W :=
  L.ofFun W (fun i => f i (fun j => L.repr W (a j) i))
theorem liftOp_ofFun {n : Nat} (f : I → (Fin n → W) → W) (a : Fin n → I → W) :
    L.liftOp W f (fun j => L.ofFun W (a j)) = L.ofFun W (fun i => f i (fun j => a j i)) := by
  apply (L.ofFun_eq W _ _).mpr
  apply L.mono (L.fin_conj n (fun j i => L.repr W (L.ofFun W (a j)) i = a j i)
    (fun j => L.repr_equiv W (a j)))
  intro i hi
  exact congrArg (f i) (funext hi)

end UltraLarge
end NFUTopos
