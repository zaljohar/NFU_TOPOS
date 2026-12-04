import NFUTopos.ZFCConcreteShift

namespace NFUTopos
namespace ZFCConcrete
namespace ShiftFrame
open ZFFormula Data
universe u
variable {W : Type u} {m : W → W → Prop} {d : Data m}
variable (s : ShiftFrame d)

-- The five residue classes distinguish original variables, the three
-- families of fixed source-model parameters, and bound scratch variables.
def intIndex : Int → Nat
  | .ofNat n => 2*n
  | .negSucc n => 2*n+1

def indexInt (n : Nat) : Int := if n%2=0 then .ofNat (n/2) else .negSucc (n/2)

theorem indexInt_intIndex (k : Int) : indexInt (intIndex k) = k := by
  cases k with
  | ofNat n =>
    have h₁ : (2*n)%2=0 := by omega
    have h₂ : (2*n)/2=n := by omega
    simp [intIndex,indexInt,h₁,h₂]
  | negSucc n =>
    have h₁ : (2*n+1)%2≠0 := by omega
    have h₂ : (2*n+1)/2=n := by omega
    simp [intIndex,indexInt,h₁,h₂]

def varSlot (i : Nat) : Nat := 5*i
def carrierSlot (k : Int) : Nat := 5*intIndex k+1
def setSlot (k : Int) : Nat := 5*intIndex k+2
def markerSlot (k : Int) : Nat := 5*intIndex k+3

/-- Only these designated parameter slots matter. No restrictions on
    the remaining scratch slots are needed for the translation proof. -/
def Good (v w : Nat → W) : Prop :=
  (∀ i, w (varSlot i) = v i) ∧
  (∀ k, w (carrierSlot k) = s.move k d.U) ∧
  (∀ k, w (setSlot k) = s.move k d.S) ∧
  (∀ k, w (markerSlot k) = s.move k d.V)

noncomputable def extendVal (v : Nat → W) : Nat → W := fun n =>
  if n%5=0 then v (n/5)
  else if n%5=1 then s.move (indexInt (n/5)) d.U
  else if n%5=2 then s.move (indexInt (n/5)) d.S
  else if n%5=3 then s.move (indexInt (n/5)) d.V
  else d.U

theorem slot_div (i r : Nat) (hr : r < 5) : (5*i+r)/5=i := by omega
theorem slot_mod (i r : Nat) (hr : r < 5) : (5*i+r)%5=r := by omega

theorem good_extend (v : Nat → W) : s.Good v (s.extendVal v) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    have h₁ : (5*i)%5=0 := by omega
    have h₂ : (5*i)/5=i := by omega
    simp [extendVal,varSlot,h₁,h₂]
  · intro k
    simp [extendVal,carrierSlot,slot_div _ 1 (by decide),slot_mod _ 1 (by decide),indexInt_intIndex]
  · intro k
    simp [extendVal,setSlot,slot_div _ 2 (by decide),slot_mod _ 2 (by decide),indexInt_intIndex]
  · intro k
    simp [extendVal,markerSlot,slot_div _ 3 (by decide),slot_mod _ 3 (by decide),indexInt_intIndex]

theorem good_scratch {v w : Nat → W} (h : s.Good v w) (r : Nat) (hr : r%5=4) (a : W) :
    s.Good v (update w r a) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    have hn : varSlot i ≠ r := by unfold varSlot; omega
    simpa [update,hn] using h.1 i
  · intro k
    have hn : carrierSlot k ≠ r := by unfold carrierSlot; omega
    simpa [update,hn] using h.2.1 k
  · intro k
    have hn : setSlot k ≠ r := by unfold setSlot; omega
    simpa [update,hn] using h.2.2.1 k
  · intro k
    have hn : markerSlot k ≠ r := by unfold markerSlot; omega
    simpa [update,hn] using h.2.2.2 k

theorem good_var {v w : Nat → W} (h : s.Good v w) (i : Nat) (a : W) :
    s.Good (update v i a) (update w (varSlot i) a) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro j
    by_cases e : j=i
    · subst j; simp [update]
    · have hn : varSlot j ≠ varSlot i := by unfold varSlot; omega
      simpa [update,e,hn] using h.1 j
  · intro k
    have hn : carrierSlot k ≠ varSlot i := by unfold carrierSlot varSlot; omega
    simpa [update,hn] using h.2.1 k
  · intro k
    have hn : setSlot k ≠ varSlot i := by unfold setSlot varSlot; omega
    simpa [update,hn] using h.2.2.1 k
  · intro k
    have hn : markerSlot k ≠ varSlot i := by unfold markerSlot varSlot; omega
    simpa [update,hn] using h.2.2.2 k

/-- Compile a term to a first-order graph with a designated scratch output.
    The two recursive graph tests are in disjoint scopes; their temporary
    bindings may reuse slots without capturing the other test. -/
def termCode : ATerm → Nat → ZFFormula
  | .var i, r => .eq r (varSlot i)
  | .pair k a b, r => .ex (r+5) (.ex (r+10)
      ((termCode a (r+5)).conj ((termCode b (r+10)).conj
        (taggedPairCode (r+5) (r+10) (markerSlot k) r))))

theorem term_code_correct (t : ATerm) (r : Nat) (hr : r%5=4)
    (v w : Nat → W) (hw : s.Good v w) :
    (termCode t r).eval m w ↔ w r = t.eval s.ambient v := by
  induction t generalizing r v w with
  | var i =>
    change w r = w (varSlot i) ↔ w r = v i
    rw [hw.1 i]
  | pair k a b ia ib =>
    have h₁ : (r+5)%5=4 := by omega
    have h₂ : (r+10)%5=4 := by omega
    have h (x y : W) : s.Good v (update (update w (r+5) x) (r+10) y) :=
      s.good_scratch (s.good_scratch hw _ h₁ x) _ h₂ y
    have hr₁ : r ≠ r+5 := by omega
    have hr₂ : r ≠ r+10 := by omega
    have h₁₂ : r+5 ≠ r+10 := by omega
    have hx (x y : W) : update (update w (r+5) x) (r+10) y (r+5) = x := by simp [update,h₁₂]
    have hy (x y : W) : update (update w (r+5) x) (r+10) y (r+10) = y := by simp [update]
    have hz (x y : W) : update (update w (r+5) x) (r+10) y r = w r := by simp [update,hr₁,hr₂]
    simp only [termCode,eval_ex,eval_conj]
    constructor
    · rintro ⟨x,y,ha,hb,hp⟩
      have ea := (ia (r+5) h₁ v _ (h x y)).mp ha
      have eb := (ib (r+10) h₂ v _ (h x y)).mp hb
      rw [hx] at ea
      rw [hy] at eb
      have ep := (eval_taggedPair d.zfc _ _ _ _ _).mp hp
      rw [hz,hx,hy,(h x y).2.2.2 k,ea,eb] at ep
      exact ep
    · intro hp
      let x := a.eval s.ambient v
      let y := b.eval s.ambient v
      refine ⟨x,y,?_,?_,?_⟩
      · apply (ia (r+5) h₁ v _ (h x y)).mpr
        rw [hx]
      · apply (ib (r+10) h₂ v _ (h x y)).mpr
        rw [hy]
      · apply (eval_taggedPair d.zfc _ _ _ _ _).mpr
        rw [hz,hx,hy,(h x y).2.2.2 k]
        exact hp

/-- The common two-term atomic compilation and its semantic lemma. -/
def binaryCode (a b : ATerm) (p : ZFFormula) : ZFFormula :=
  .ex 4 (.ex 9 ((termCode a 4).conj ((termCode b 9).conj p)))

theorem binary_correct (a b : ATerm) (p : ZFFormula) (v w : Nat → W) (hw : s.Good v w)
    (R : W → W → Prop)
    (hp : ∀ x y, p.eval m (update (update w 4 x) 9 y) ↔ R x y) :
    (binaryCode a b p).eval m w ↔ R (a.eval s.ambient v) (b.eval s.ambient v) := by
  have h (x y : W) := s.good_scratch (s.good_scratch hw 4 (by decide) x) 9 (by decide) y
  simp only [binaryCode,eval_ex,eval_conj]
  constructor
  · rintro ⟨x,y,ha,hb,hr⟩
    have ea := (s.term_code_correct a 4 (by decide) v _ (h x y)).mp ha
    have eb := (s.term_code_correct b 9 (by decide) v _ (h x y)).mp hb
    simp [update] at ea eb
    exact ea ▸ eb ▸ (hp x y).mp hr
  · intro hr
    let x := a.eval s.ambient v
    let y := b.eval s.ambient v
    refine ⟨x,y,?_,?_,(hp x y).mpr hr⟩
    · apply (s.term_code_correct a 4 (by decide) v _ (h x y)).mpr
      simp [update,x]
    · apply (s.term_code_correct b 9 (by decide) v _ (h x y)).mpr
      simp [update,y]

/-- Translation of every finite ambient formula, without any occurrence
    of the external automorphism in the object-language formula. -/
def formulaCode : AFormula → ZFFormula
  | .eq a b => binaryCode a b (.eq 4 9)
  | .mem a b => binaryCode a b (.mem 4 9)
  | .isSet k a => .ex 4 ((termCode a 4).conj (.mem 4 (setSlot k)))
  | .bot => .bot
  | .imp p q => .imp (formulaCode p) (formulaCode q)
  | .conj p q => (formulaCode p).conj (formulaCode q)
  | .all i k p => .all (varSlot i) (.imp (.mem (varSlot i) (carrierSlot k)) (formulaCode p))

theorem formula_code_correct (p : AFormula) (v w : Nat → W) (hw : s.Good v w) :
    (formulaCode p).eval m w ↔ p.eval s.ambient v := by
  induction p generalizing v w with
  | eq a b =>
    exact s.binary_correct a b (.eq 4 9) v w hw Eq (fun x y => by simp [ZFFormula.eval,update])
  | mem a b =>
    exact s.binary_correct a b (.mem 4 9) v w hw m (fun x y => by simp [ZFFormula.eval,update])
  | isSet k a =>
    have h (x : W) := s.good_scratch hw 4 (by decide) x
    simp only [formulaCode,eval_ex,eval_conj]
    constructor
    · rintro ⟨x,hx,hmem⟩
      have he := (s.term_code_correct a 4 (by decide) v _ (h x)).mp hx
      simp [update] at he
      change m (update w 4 x 4) (update w 4 x (setSlot k)) at hmem
      rw [(h x).2.2.1 k] at hmem
      simpa [update,he,AFormula.eval,ambient] using hmem
    · intro ha
      let x := a.eval s.ambient v
      refine ⟨x,?_,?_⟩
      · apply (s.term_code_correct a 4 (by decide) v _ (h x)).mpr
        simp [update,x]
      · change m (update w 4 x 4) (update w 4 x (setSlot k))
        rw [(h x).2.2.1 k]
        simpa [update,x,AFormula.eval,ambient] using ha
  | bot => exact Iff.rfl
  | imp p q ip iq =>
    change ((formulaCode p).eval m w → (formulaCode q).eval m w) ↔
      (p.eval s.ambient v → q.eval s.ambient v)
    exact ⟨fun h x => (iq v w hw).mp (h ((ip v w hw).mpr x)),
      fun h x => (iq v w hw).mpr (h ((ip v w hw).mp x))⟩
  | conj p q ip iq =>
    rw [formulaCode,eval_conj]
    exact and_congr (ip v w hw) (iq v w hw)
  | all i k p ih =>
    change (∀ x, m (update w (varSlot i) x (varSlot i)) (update w (varSlot i) x (carrierSlot k)) →
      (formulaCode p).eval m (update w (varSlot i) x)) ↔
      (∀ x, m x (s.move k d.U) → p.eval s.ambient (update v i x))
    constructor
    · intro h x hx
      have hh := s.good_var hw i x
      apply (ih (update v i x) (update w (varSlot i) x) hh).mp
      apply h x
      rw [hh.2.1 k]
      simpa [update] using hx
    · intro h x hx
      have hh := s.good_var hw i x
      apply (ih (update v i x) (update w (varSlot i) x) hh).mpr
      apply h x
      rw [hh.2.1 k] at hx
      simpa [update] using hx

/-- All translated stratified formulas satisfy separation on U. -/
theorem separation (p : AFormula) (v : Nat → W) (i : Nat) (k : Int) :
    d.cut.internal (fun x => p.eval s.ambient (update v i (s.enc k x))) := by
  have h := s.pullback_internal k (formulaCode p) (s.extendVal v) (varSlot i)
  have he : (fun x : d.El => (formulaCode p).eval m (update (s.extendVal v) (varSlot i) (s.enc k x))) =
      (fun x : d.El => p.eval s.ambient (update v i (s.enc k x))) := by
    funext x
    exact propext (s.formula_code_correct p _ _ (s.good_var (s.good_extend v) i (s.enc k x)))
  rw [he] at h
  exact h

noncomputable def shiftData : ShiftData d.signature d.cut.internal W where
  ambient := s.ambient
  enc := s.enc
  enc_inj := s.enc_inj
  in_carrier := s.in_carrier
  onto_carrier := s.onto_carrier
  pair_law := s.pair_law
  set_law := s.set_law
  mem_law := s.mem_law
  separation := s.separation

end ShiftFrame

/-- Exact semantic endpoint, with no additional assumptions on the source
    model. This proof source has not been elaborated or kernel checked. -/
theorem relative_model_consistency_proof : RelativeModelGoal := by
  intro h
  obtain ⟨W,m,d,⟨s⟩⟩ := exists_shift_frame h
  exact target_from_presentation d.presentation s.shiftData d.nonempty d.sethood d.extensionality

end ZFCConcrete
end NFUTopos
