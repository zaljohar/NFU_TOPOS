import NFUTopos.ZFCOmegaInduction
import NFUTopos.RankCut

namespace NFUTopos
namespace ZFDefinableCut
universe u
variable {W : Type u} {m : W → W → Prop}
open ZFNatural

/-- The external carrier of an actual internal source-model set. -/
abbrev Carrier (m : W → W → Prop) (a : W) := {x : W // m x a}

/-- Internal subsets must be represented by a source-model set with EXACTLY
    the displayed members, not merely the same trace on the carrier. -/
def Internal (m : W → W → Prop) (a : W) (X : Carrier m a → Prop) : Prop :=
  ∃ b : W, ∀ x : W, m x b ↔ ∃ z : Carrier m a, z.val = x ∧ X z

/-- A stage predicate is a pure membership formula with parameters v,
    evaluated at an internal natural i and a source-model element x. -/
def Stage (p : ZFFormula) (v : Nat → W) (i x : W) : Prop :=
  p.eval m (update (update v 0 i) 1 x)

/-- A formula expressing that the internal set at name 3 has a member
    outside the stage at name 0. The stage formula is capture-free. -/
def badCode (p : ZFFormula) : ZFFormula :=
  ZFFormula.ex 2 ((ZFFormula.mem 2 3).conj
    (ZFCode.inst2 p 0 1 0 2).neg)

theorem eval_badCode (p : ZFFormula) (v : Nat → W) (b i : W) :
    (badCode p).eval m (update (update (ZFCode.extend v) 3 b) 0 i) ↔
      ∃ x, m x b ∧ ¬ Stage (m := m) p v i x := by
  let w := update (update (ZFCode.extend v) 3 b) 0 i
  have hw (x : W) : ZFCode.params (update w 2 x) = v := by
    simp [w]
  have ha (x : W) : (update w 2 x) 0 = i := by simp [w,update]
  have hb (x : W) : (update w 2 x) 3 = b := by simp [w,update]
  change (badCode p).eval m w ↔ _
  rw [badCode,ZFFormula.eval_ex]
  apply exists_congr
  intro x
  have hi := ZFCode.eval_inst2 m (update w 2 x) p 0 1 0 2
    (by decide) (by decide) (by decide)
  simp only [ZFFormula.eval_conj,ZFCode.eval_mem,ZFFormula.eval_neg,
    ZFCode.update_at,hi,hw,ha,hb,Stage]

/-- This is the actual overspill instance needed for any definable rank
    stage sequence, obtained using the pure first-order induction theorem.
    The carrier, stage formula and parameters all belong to one model. -/
theorem stage_overspill (h : ZFCAxioms m) {O c a : W}
    (hO : IsOmega m O) (hc : m c O) (hcns : ∀ n, c ≠ numeral h n)
    (p : ZFFormula) (v : Nat → W) (X : Carrier m a → Prop)
    (hX : Internal m a X)
    (hstd : ∀ n, ∃ x, X x ∧ ¬ Stage (m := m) p v (numeral h n) x.val) :
    ∃ k, m k O ∧ (∀ n, m (numeral h n) k) ∧
      ∃ x, X x ∧ ¬ Stage (m := m) p v k x.val := by
  obtain ⟨b,hb⟩ := hX
  let w := update (ZFCode.extend v) 3 b
  have hP (i : W) : (badCode p).eval m (update w 0 i) ↔
      ∃ x : Carrier m a, X x ∧ ¬ Stage (m := m) p v i x.val := by
    rw [show (badCode p).eval m (update w 0 i) ↔
      ∃ x : W, m x b ∧ ¬ Stage (m := m) p v i x from eval_badCode p v b i]
    constructor
    · rintro ⟨x,hxb,hnot⟩
      obtain ⟨z,hz,hzX⟩ := (hb x).mp hxb
      exact ⟨z,hzX,hz.symm ▸ hnot⟩
    · rintro ⟨z,hz,hnot⟩
      exact ⟨z.val,(hb z.val).mpr ⟨z,rfl,hz⟩,hnot⟩
  obtain ⟨k,hk,hlarge,hbad⟩ := formula_overspill h hO hc hcns
    (badCode p) w 0 (fun n => (hP _).mpr (hstd n))
  exact ⟨k,hk,hlarge,(hP k).mp hbad⟩

/-- Build the frozen RankCut interface with genuine overspill, from an
    internal carrier and a definable monotone family of stages. No extra
    least-number or overspill hypothesis is accepted. The existence of
    the particular stage family used by the target model is a separate
    outstanding construction. -/
noncomputable def toRankCut (h : ZFCAxioms m) {O c a : W}
    (hO : IsOmega m O) (hc : m c O) (hcns : ∀ n, c ≠ numeral h n)
    (p : ZFFormula) (v : Nat → W)
    (hmono : ∀ i j, m i O → m j O → (i = j ∨ m i j) → ∀ x,
      Stage (m := m) p v i x → Stage (m := m) p v j x) :
    RankCut (Carrier m a) (Carrier m O) where
  internal := Internal m a
  std n := ⟨numeral h n,numeral_in_inductive h hO.1 n⟩
  le i j := i.val = j.val ∨ m i.val j.val
  stage i x := Stage (m := m) p v i.val x.val
  mono i j hij x hx := hmono i.val j.val i.property j.property hij x.val hx
  overspill X hX hstd := by
    obtain ⟨k,hk,hlarge,x,hx,hnot⟩ := stage_overspill h hO hc hcns p v X hX hstd
    exact ⟨⟨k,hk⟩,fun n => Or.inr (hlarge n),x,hx,hnot⟩

end ZFDefinableCut
end NFUTopos
