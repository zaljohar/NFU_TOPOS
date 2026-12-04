import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.Filter.AtTopBot.Finset
import NFUTopos.UltraCore
namespace NFUTopos
universe u v
open Filter

/-- Only the ordinary ultrafilter lemma from Mathlib is used here. All
    custom model-theory preservation statements are proved in UltraCore. -/
def UltraLarge.ofUltrafilter {I : Type v} (f : Ultrafilter I) : UltraLarge I where
  large P := ∀ᶠ i in (f : Filter I), P i
  truth := Filter.Eventually.of_forall (fun _ => True.intro)
  falsity := by
    change ¬ ((∅ : Set I) ∈ f)
    exact Ultrafilter.empty_notMem
  mono h hh := h.mono hh
  conj h h' := h.and h'
  neg P := Ultrafilter.eventually_not
  implication P Q := Ultrafilter.eventually_imp

/-- An ultrafilter extending the cofinal filter on finite lists of requirements
    (represented as Finsets). Each individual requirement is large. -/
theorem exists_cofinal_ultra (C : Type v) :
    ∃ L : UltraLarge (Finset C), ∀ c, L.large (fun s => c ∈ s) := by
  classical
  obtain ⟨f,hf⟩ := Ultrafilter.exists_le (Filter.atTop : Filter (Finset C))
  refine ⟨UltraLarge.ofUltrafilter f,?_⟩
  intro c
  change ∀ᶠ s in (f : Filter (Finset C)), c ∈ s
  have h := Filter.Eventually.filter_mono hf (Filter.eventually_ge_atTop ({c} : Finset C))
  exact h.mono (fun s hs => hs (by simp))

namespace UltraLarge
variable {I : Type v} (L : UltraLarge I) {W : Type u} (M : I → EMData W)

theorem tupleVal_class {n : Nat} (c : I → W) (a : Fin n → I → W) :
    tupleVal (L.ofFun W c) (fun j => L.ofFun W (a j)) =
    (fun k => L.ofFun W (fun i => tupleVal (c i) (fun j => a j i) k)) := by
  funext k
  by_cases h : k < n <;> simp [tupleVal,h]

/-- The pointwise Skolem functions descend to the ultrapower and still satisfy
    their existential witness laws. No additional witness axiom is assumed. -/
noncomputable def upData (z : W) : EMData (L.UP W) where
  mem := L.mem W (fun i => (M i).mem)
  fixed k := L.ofFun W (fun i => (M i).fixed k)
  inds k := L.ofFun W (fun i => (M i).inds k)
  op p j n a := L.liftOp W (fun i => (M i).op p j n) a
  witness := by
    intro p j n a h
    obtain ⟨w,hw⟩ := h
    let c : I → W := fun i => (M i).fixed 0
    let ar (k : Fin n) : I → W := L.repr W (a k)
    let v (k : Nat) : I → W := fun i => tupleVal (c i) (fun t => ar t i) k
    let f : I → W := L.repr W w
    let g : I → W := fun i => (M i).op p j n (fun t => ar t i)
    have ha : (fun k => L.ofFun W (ar k)) = a := funext (fun k => L.repr_spec W (a k))
    have hv : (fun k => L.ofFun W (v k)) = tupleVal (L.ofFun W c) a := by
      rw [← ha, L.tupleVal_class c ar]
    have hw' : p.eval (L.mem W (fun i => (M i).mem)) (fun k => L.ofFun W (update v j f k)) := by
      rw [L.valuation_update W, hv]
      change p.eval _ (update (tupleVal (L.ofFun W c) a) j (L.ofFun W f))
      rw [show L.ofFun W f = w from L.repr_spec W w]
      exact hw
    have hlarge := (L.los W (fun i => (M i).mem) z p (update v j f)).mp hw'
    have hresult : L.large (fun i => p.eval (M i).mem (fun k => update v j g k i)) := by
      apply L.mono hlarge
      intro i hi
      rw [UltraLarge.point_update W v j f i] at hi
      rw [UltraLarge.point_update W v j g i]
      exact (M i).witness p j n (fun t => ar t i) ⟨f i,hi⟩
    have hfinal := (L.los W (fun i => (M i).mem) z p (update v j g)).mpr hresult
    rw [L.valuation_update W, hv] at hfinal
    exact hfinal

/-- All finite Skolem term computations commute with taking classes. -/
theorem up_value (z : W) (s : EMTerm) :
    (L.upData M z).value s = L.ofFun W (fun i => (M i).value s) := by
  induction s with
  | fixed k => rfl
  | ind k => rfl
  | app p j n args ih =>
    change L.liftOp W (fun i => (M i).op p j n)
      (fun k => (L.upData M z).value (args k)) =
      L.ofFun W (fun i => (M i).op p j n (fun k => (M i).value (args k)))
    rw [show (fun k => (L.upData M z).value (args k)) =
      (fun k => L.ofFun W (fun i => (M i).value (args k))) from funext ih]
    exact L.liftOp_ofFun W _ _

end UltraLarge

/-- A first-order assertion about finitely many Skolem terms, with arbitrary
    free-name assignments. The formula itself has a finite variable bound. -/
structure EMConstraint where
  formula : ZFFormula
  args : Nat → EMTerm

namespace EMConstraint
 def Holds {W : Type u} (c : EMConstraint) (M : EMData W) : Prop :=
  c.formula.eval M.mem (fun k => M.value (c.args k))

 def shiftTest (k : Int) (s t : EMTerm) : EMConstraint where
  formula := ((ZFFormula.eq 0 1).iff (.eq 2 3)).conj
    ((ZFFormula.mem 0 1).iff (.mem 2 3))
  args n := if n = 0 then s else if n = 1 then t else if n = 2 then s.shift k else t.shift k

 theorem holds_shiftTest {W : Type u} (M : EMData W) (k : Int) (s t : EMTerm) :
    (shiftTest k s t).Holds M ↔
      (M.value s = M.value t ↔ M.value (s.shift k) = M.value (t.shift k)) ∧
      (M.mem (M.value s) (M.value t) ↔ M.mem (M.value (s.shift k)) (M.value (t.shift k))) := by
  simp [Holds,shiftTest]
end EMConstraint

namespace UltraLarge
variable {I : Type v} (L : UltraLarge I) {W : Type u} (M : I → EMData W)

theorem up_constraint (z : W) (c : EMConstraint) :
    c.Holds (L.upData M z) ↔ L.large (fun i => c.Holds (M i)) := by
  change c.formula.eval (L.mem W (fun i => (M i).mem))
    (fun k => (L.upData M z).value (c.args k)) ↔ _
  rw [show (fun k => (L.upData M z).value (c.args k)) =
    (fun k => L.ofFun W (fun i => (M i).value (c.args k))) from
      funext (fun k => L.up_value M z (c.args k))]
  exact L.los W (fun i => (M i).mem) z c.formula _
end UltraLarge

/-- Compactness specialized to the Skolem structures used in the proof.
    All finite fragments must have a model on the same given ambient carrier
    W, which is exactly what the Ramsey argument provides. The resulting
    model may have a different carrier. It satisfies full ZFC and every
    requirement, while retaining genuine Skolem witness functions. -/
theorem em_compactness (C : Type) (tests : C → EMConstraint) {W : Type} (z : W)
    (hfinite : ∀ s : Finset C, ∃ M : EMData W,
      ZFCAxioms M.mem ∧ ∀ c ∈ s, (tests c).Holds M) :
    ∃ V : Type, ∃ M : EMData V, ZFCAxioms M.mem ∧ ∀ c, (tests c).Holds M := by
  classical
  obtain ⟨L,hL⟩ := exists_cofinal_ultra C
  let M (s : Finset C) : EMData W := Classical.choose (hfinite s)
  have hM (s : Finset C) : ZFCAxioms (M s).mem ∧ ∀ c ∈ s, (tests c).Holds (M s) :=
    Classical.choose_spec (hfinite s)
  refine ⟨L.UP W,L.upData M z,?_,?_⟩
  · exact L.zfc W (fun s => (M s).mem) z (fun s => (hM s).1)
  · intro c
    apply (L.up_constraint M z (tests c)).mpr
    exact L.mono (hL c) (fun s hs => (hM s).2 c hs)

end NFUTopos
