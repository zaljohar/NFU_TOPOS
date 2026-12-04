import NFUTopos.ZFCLimitOrdinal
import NFUTopos.ZFCPowerStages

namespace NFUTopos
namespace ZFPowerStages
open ZFNatural ZFOrdinal
universe u
variable {W : Type u} {m : W → W → Prop}

/-- The seed chain uses only internal finite powerset iteration and union,
    rather than the entire transfinite rank hierarchy. -/
noncomputable def closedSeed (h : ZFCAxioms m) {O : W} (hO : IsOmega m O) :
    Nat → {x : W // Closed m x ∧ m O x}
  | 0 => ⟨Classical.choose (closed_hull_exists h hO (omega_transitive h hO)),
      Classical.choose_spec (closed_hull_exists h hO (omega_transitive h hO))⟩
  | n+1 =>
    let a := closedSeed h hO n
    let hex := closed_hull_exists h hO a.property.1.1
    let b := Classical.choose hex
    let hb := Classical.choose_spec hex
    ⟨b,hb.1,hb.1.1 a.val O hb.2 a.property.2⟩

theorem closedSeed_mem (h : ZFCAxioms m) {O : W} (hO : IsOmega m O) (i j : Nat) (hij : i < j) :
    m (closedSeed h hO i).val (closedSeed h hO j).val := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    have hstep : m (closedSeed h hO j).val (closedSeed h hO (j+1)).val :=
      (Classical.choose_spec (closed_hull_exists h hO (closedSeed h hO j).property.1.1)).2
    by_cases e : i = j
    · exact e.symm ▸ hstep
    · exact (closedSeed h hO (j+1)).property.1.1 _ _ hstep (ih i (by omega))

-- Reuse the previous marker and chain requirement types. Only the unary
-- test changes: here it asserts closure, rather than being a limit ordinal.
def closedTestCode : LimitTest → ZFFormula
  | .isLimit => closedCode
  | .aboveOmega => .mem 2 0

theorem closed_seed_exists {W : Type} {m : W → W → Prop} (h : ZFCAxioms m) (rs : List LimitReq) :
    ∃ (fixed : Nat → W) (seed : Nat → W),
      (∀ c, EMRequirement.fixed c ∈ rs → (markerCode c).eval m fixed) ∧
      (∀ a i, EMRequirement.unary a i ∈ rs → ∀ n,
        (closedTestCode a).eval m (fun k => if k = 0 then seed n else fixed k)) ∧
      (∀ b i j (hh : i < j), EMRequirement.binary b i j hh ∈ rs → ∀ n l, n < l →
        (chainCode b).eval m (fun k => if k = 0 then seed n else if k = 1 then seed l else fixed k)) := by
  let rs' : List MarkerReq := .fixed .omega :: limitFixedOnly rs
  obtain ⟨v,_,hv,_,_⟩ := marker_seed_exists h rs'
  let O := v 2
  have hO : IsOmega m O := by
    have hh := hv .omega (by simp [rs'])
    simpa [markerCode,O,update] using hh
  let s := closedSeed h hO
  refine ⟨v,fun n => (s n).val,?_,?_,?_⟩
  · intro c hc
    exact hv c (by simp [rs',limitFixedOnly_mem rs c hc])
  · intro t i _ n
    cases t with
    | isLimit => simpa [closedTestCode] using (s n).property.1
    | aboveOmega => simpa [closedTestCode,O] using (s n).property.2
  · intro b i j hij _ n l hnl
    simpa [chainCode,s] using closedSeed_mem h hO n l hnl

theorem exists_closed_shift_hull (h : HasZFCModel) :
    ∃ V : Type, ∃ M : EMData V, ZFCAxioms M.hmem ∧ M.ShiftInvariant ∧
      (∀ t, (EMRequirement.fixedTest (markerCode t)).Holds M) ∧
      (∀ i, Closed M.hmem (M.indIn i) ∧ M.hmem (M.fixedIn 2) (M.indIn i)) ∧
      (∀ i j, i < j → M.hmem (M.indIn i) (M.indIn j)) := by
  classical
  obtain ⟨W,m,hm⟩ := h
  let z := Classical.choice hm.nonempty
  obtain ⟨V,M,hM,hs,hfixed,hunary,hchain⟩ :=
    EMRequirement.combined_compactness m hm z markerCode closedTestCode chainCode (closed_seed_exists hm)
  refine ⟨V,M,M.hull_zfc hM,hs,hfixed,?_,?_⟩
  · intro i
    have lift (p : ZFFormula) (hp : (EMRequirement.unaryTest p i).Holds M) :
        p.eval M.hmem (fun k => if k = 0 then M.indIn i else M.fixedIn k) := by
      apply (M.elementary _ _).mpr
      have he : (fun k => (if k = 0 then M.indIn i else M.fixedIn k).val) =
          (fun k => M.value ((EMRequirement.unaryTest p i).args k)) := by
        funext k
        by_cases hk : k = 0 <;> simp [hk,EMRequirement.unaryTest,EMData.indIn,EMData.fixedIn,EMData.termIn]
      rw [he]
      exact hp
    exact ⟨by simpa [closedTestCode] using lift _ (hunary .isLimit i),
      by simpa [closedTestCode] using lift _ (hunary .aboveOmega i)⟩
  · intro i j hij
    have hh := hchain () i j hij
    simpa [chainCode,EMRequirement.binaryTest,EMConstraint.Holds,EMData.hmem,EMData.indIn,EMData.termIn] using hh

/-- Alternate source-model endpoint: U, j(U) and B are genuine transitive
    sets closed under pairing and powersets of their members, with
    j(U) in B in U. The model is omega-nonstandard. This avoids the need
    for a full transfinite rank hierarchy at the interpretation stage. -/
theorem exists_closed_shift (h : HasZFCModel) :
    ∃ W : Type, ∃ m : W → W → Prop, ∃ hZ : ZFCAxioms m,
      ∃ j : EMData.MemAutomorphism W m, ∃ O c U B : W,
      IsOmega m O ∧ m c O ∧ (∀ n, c ≠ numeral hZ n) ∧ j.toFun c = c ∧
      Closed m U ∧ Closed m (j.toFun U) ∧ Closed m B ∧ m (j.toFun U) B ∧ m B U := by
  obtain ⟨V,M,hZ,hS,hF,hCl,hchain⟩ := exists_closed_shift_hull h
  let j := M.automorphism hS (-2)
  let U := M.indIn 0
  let B := M.indIn (-1)
  have hj : j.toFun U = M.indIn (-2) := by
    change M.shiftMap (-2) (M.indIn 0) = M.indIn (-2)
    simpa using M.shiftMap_ind hS (-2) 0
  refine ⟨M.Hull,M.hmem,hZ,j,M.fixedIn 2,M.fixedIn 1,U,B,?_,?_,?_,?_,(hCl 0).1,?_,(hCl (-1)).1,?_,hchain (-1) 0 (by decide)⟩
  · simpa [markerCode,update] using marker_hull_eval M hF .omega
  · exact marker_hull_eval M hF .member
  · intro n hn
    have hh := marker_hull_eval M hF (.avoid n)
    change M.fixedIn 1 ≠ M.fixedIn (n+3) at hh
    rw [marker_slots M hZ hF n] at hh
    exact hh hn
  · exact M.shiftMap_fixed hS (-2) 1
  · rw [hj]; exact (hCl (-2)).1
  · rw [hj]; exact hchain (-2) (-1) (by decide)

end ZFPowerStages
end NFUTopos
