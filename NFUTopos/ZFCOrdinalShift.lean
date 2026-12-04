import NFUTopos.ZFCOmegaInduction

namespace NFUTopos
namespace ZFOrdinal
universe u
variable {W : Type u} {m : W → W → Prop}
open ZFNatural

/-- External standard finite iteration of the internal ordinal successor.
    This is not an internal transfinite recursion. -/
noncomputable def advance (h : ZFCAxioms m) : Nat → W → W
  | 0, x => x
  | n+1, x => advance h n (succ h x)

@[simp] theorem advance_zero (h : ZFCAxioms m) (x : W) : advance h 0 x = x := rfl
@[simp] theorem advance_succ (h : ZFCAxioms m) (n : Nat) (x : W) :
    advance h (n+1) x = advance h n (succ h x) := rfl

theorem advance_add (h : ZFCAxioms m) (n k : Nat) (x : W) :
    advance h (n+k) x = advance h k (advance h n x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [show n+1+k = (n+k)+1 by omega]
    simp only [advance_succ,ih]

theorem advance_ordinal (h : ZFCAxioms m) (n : Nat) {x : W} (hx : Ordinal m x) :
    Ordinal m (advance h n x) := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih => exact ih (successor_ordinal hx (succ_spec h x))

theorem advance_mem (h : ZFCAxioms m) {x : W} (i j : Nat) (hij : i < j) :
    m (advance h i x) (advance h j x) := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    have he : advance h (j+1) x = succ h (advance h j x) := by
      rw [advance_add]; rfl
    rw [he]
    apply (succ_spec h _ _).mpr
    by_cases e : i = j
    · exact Or.inr (congrArg (fun n => advance h n x) e)
    · exact Or.inl (ih i (by omega))

/-- A distinct pure membership formula for each STANDARD finite gap.
    Free names 0 and 1 are the lower and upper ordinal. Bound variables
    are kept apart by the capture-free two-slot instantiation operation. -/
def gapCode : Nat → ZFFormula
  | 0 => .mem 0 1
  | n+1 => ZFFormula.ex 2
      ((ZFFormula.all 3 ((ZFFormula.mem 3 2).iff
        ((ZFFormula.mem 3 0).disj (.eq 3 0)))).conj
        (ZFCode.inst2 (gapCode n) 0 1 2 1))

theorem eval_gapCode (h : ZFCAxioms m) (n : Nat) (v : Nat → W) :
    (gapCode n).eval m v ↔ m (advance h n (v 0)) (v 1) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    have hh : (gapCode (n+1)).eval m v ↔ ∃ x, IsSucc m (v 0) x ∧
        m (advance h n x) (v 1) := by
      simp [gapCode,ih,update,IsSucc]
    rw [hh,advance_succ]
    constructor
    · rintro ⟨x,hx,hm⟩
      have he := succ_unique h hx (succ_spec h _)
      exact he ▸ hm
    · intro hm
      exact ⟨succ h (v 0),succ_spec h _,hm⟩

inductive OrdinalTest where
  | ordinal
  | aboveOmega

def ordinalTestCode : OrdinalTest → ZFFormula
  | .ordinal => ordinalCode
  | .aboveOmega => .mem 2 0

abbrev OrdinalReq := EMRequirement MarkerTest OrdinalTest Nat

/-- Retain exactly the fixed-marker requirements; add the omega requirement
    explicitly when applying the previously proved finite seed lemma. -/
def fixedOnly : List OrdinalReq → List MarkerReq
  | [] => []
  | .fixed t :: rs => .fixed t :: fixedOnly rs
  | _ :: rs => fixedOnly rs

theorem fixedOnly_mem (rs : List OrdinalReq) (t : MarkerTest)
    (ht : EMRequirement.fixed t ∈ rs) : EMRequirement.fixed t ∈ fixedOnly rs := by
  induction rs with
  | nil => simp at ht
  | cons r rs ih =>
    simp only [List.mem_cons] at ht
    rcases ht with e | ht
    · subst r; simp [fixedOnly]
    · have hh := ih ht
      cases r <;> simp_all [fixedOnly]

/-- Largest STANDARD gap mentioned in a finite constraint list. -/
def maxGap : List OrdinalReq → Nat
  | [] => 0
  | .binary n _ _ _ :: rs => max n (maxGap rs)
  | _ :: rs => maxGap rs

theorem maxGap_bound (rs : List OrdinalReq) (n : Nat) (i j : Int) (hij : i < j)
    (hn : EMRequirement.binary n i j hij ∈ rs) : n ≤ maxGap rs := by
  induction rs with
  | nil => simp at hn
  | cons r rs ih =>
    simp only [List.mem_cons] at hn
    rcases hn with e | hn
    · subst r; simp [maxGap]
    · have hh := ih hn
      cases r with
      | shift q => exact hh
      | fixed t => exact hh
      | unary a k => exact hh
      | binary b k l hkl => exact le_trans hh (le_max_right _ _)

/-- Full finite realization for the infinite-ordinal/standard-gap variant.
    The seed is a sparse sequence of finite successor iterates of omega.
    This does not claim the seed consists of limit ordinals. -/
theorem ordinal_seed_exists {W : Type} {m : W → W → Prop} (h : ZFCAxioms m)
    (rs : List OrdinalReq) : ∃ (fixed : Nat → W) (seed : Nat → W),
      (∀ c, EMRequirement.fixed c ∈ rs → (markerCode c).eval m fixed) ∧
      (∀ a i, EMRequirement.unary a i ∈ rs → ∀ n,
        (ordinalTestCode a).eval m (fun k => if k = 0 then seed n else fixed k)) ∧
      (∀ b i j (hh : i < j), EMRequirement.binary b i j hh ∈ rs → ∀ n l, n < l →
        (gapCode b).eval m (fun k => if k = 0 then seed n else if k = 1 then seed l else fixed k)) := by
  let rs' : List MarkerReq := .fixed .omega :: fixedOnly rs
  obtain ⟨v,_,hv,_,_⟩ := marker_seed_exists h rs'
  let O := v 2
  have hO : IsOmega m O := by
    have hh := hv .omega (by simp [rs'])
    simpa [markerCode,O,update] using hh
  let K := maxGap rs + 1
  let seed (n : Nat) := advance h (K*n+1) O
  refine ⟨v,seed,?_,?_,?_⟩
  · intro c hc
    exact hv c (by simp [rs',fixedOnly_mem rs c hc])
  · intro a i _ n
    cases a with
    | ordinal =>
      simpa [ordinalTestCode,seed] using advance_ordinal h (K*n+1) (omega_ordinal h hO)
    | aboveOmega =>
      simpa [ordinalTestCode,seed,O] using advance_mem h (x := O) 0 (K*n+1) (by omega)
  · intro b i j hij hb n l hnl
    have hbK : b < K := by
      have hh := maxGap_bound rs b i j hij hb
      dsimp [K]; omega
    have hmul : K*(n+1) ≤ K*l := Nat.mul_le_mul_left K (by omega)
    have hi : K*n+1+b < K*l+1 := by
      rw [Nat.mul_succ] at hmul
      omega
    apply (eval_gapCode h b _).mpr
    simp only [if_true,show (0 : Nat) ≠ 1 by decide,if_false,seed,← advance_add]
    exact advance_mem h _ _ hi

/-- A stronger source-model theorem than the finite-ordinal automorphism:
    all indiscernibles are infinite ordinals and the ordered pair constraints
    give EVERY standard finite successor gap. -/
theorem exists_ordinal_shift_hull (h : HasZFCModel) :
    ∃ V : Type, ∃ (M : EMData V), ZFCAxioms M.hmem ∧ M.ShiftInvariant ∧
      (∀ t, (EMRequirement.fixedTest (markerCode t)).Holds M) ∧
      (∀ i, Ordinal M.hmem (M.indIn i) ∧ M.hmem (M.fixedIn 2) (M.indIn i)) ∧
      (∀ n i j, i < j → (EMRequirement.binaryTest (gapCode n) i j).Holds M) := by
  classical
  obtain ⟨W,m,hm⟩ := h
  let z := Classical.choice hm.nonempty
  obtain ⟨V,M,hM,hs,hfixed,hunary,hgap⟩ :=
    EMRequirement.combined_compactness m hm z markerCode ordinalTestCode gapCode (ordinal_seed_exists hm)
  refine ⟨V,M,M.hull_zfc hM,hs,hfixed,?_,hgap⟩
  intro i
  have h1 := hunary .ordinal i
  have h2 := hunary .aboveOmega i
  have lift (p : ZFFormula) (hp : (EMRequirement.unaryTest p i).Holds M) :
      p.eval M.hmem (fun k => if k = 0 then M.indIn i else M.fixedIn k) := by
    apply (M.elementary _ _).mpr
    have he : (fun k => (if k = 0 then M.indIn i else M.fixedIn k).val) =
        (fun k => M.value ((EMRequirement.unaryTest p i).args k)) := by
      funext k
      by_cases hk : k = 0 <;> simp [hk,EMRequirement.unaryTest,EMData.indIn,EMData.fixedIn,EMData.termIn]
    rw [he]
    exact hp
  exact ⟨by simpa [ordinalTestCode] using lift _ h1,
    by simpa [ordinalTestCode] using lift _ h2⟩

/-- Move a standard gap test to the elementary hull. -/
theorem hull_gap {W : Type} (M : EMData W) (hZ : ZFCAxioms M.hmem)
    (n : Nat) (i j : Int)
    (hp : (EMRequirement.binaryTest (gapCode n) i j).Holds M) :
    M.hmem (advance hZ n (M.indIn i)) (M.indIn j) := by
  let v : Nat → M.Hull := fun k => if k = 0 then M.indIn i else if k = 1 then M.indIn j else M.fixedIn k
  have hh : (gapCode n).eval M.hmem v := by
    apply (M.elementary _ _).mpr
    have he : (fun k => (v k).val) =
        (fun k => M.value ((EMRequirement.binaryTest (gapCode n) i j).args k)) := by
      funext k
      by_cases h0 : k = 0 <;> by_cases h1 : k = 1 <;>
        simp_all [v,EMRequirement.binaryTest,EMData.indIn,EMData.fixedIn,EMData.termIn]
    rw [he]
    exact hp
  simpa [v] using (eval_gapCode hZ n v).mp hh

/-- Exact new intermediate endpoint. Unlike the required final model, alpha
    need not be a LIMIT ordinal; the gap here is external-standard finite.
    In particular this does not assert delta + omega*2 < alpha. -/
theorem exists_infinite_ordinal_shift (h : HasZFCModel) :
    ∃ W : Type, ∃ m : W → W → Prop, ∃ hZ : ZFCAxioms m,
      ∃ j : EMData.MemAutomorphism W m, ∃ O c alpha : W,
      IsOmega m O ∧ m c O ∧ (∀ n, c ≠ numeral hZ n) ∧ j.toFun c = c ∧
      Ordinal m alpha ∧ Ordinal m (j.toFun alpha) ∧ m O (j.toFun alpha) ∧
      (∀ n : Nat, m (advance hZ n (j.toFun alpha)) alpha) := by
  obtain ⟨V,M,hZ,hS,hF,hOrd,hgap⟩ := exists_ordinal_shift_hull h
  let j := M.automorphism hS (-1)
  have hj : j.toFun (M.indIn 0) = M.indIn (-1) := by
    change M.shiftMap (-1) (M.indIn 0) = M.indIn (-1)
    simpa using M.shiftMap_ind hS (-1) 0
  refine ⟨M.Hull,M.hmem,hZ,j,M.fixedIn 2,M.fixedIn 1,M.indIn 0,?_,?_,?_,?_,(hOrd 0).1,?_,?_,?_⟩
  · simpa [markerCode,update] using marker_hull_eval M hF .omega
  · exact marker_hull_eval M hF .member
  · intro n hn
    have hh := marker_hull_eval M hF (.avoid n)
    change M.fixedIn 1 ≠ M.fixedIn (n+3) at hh
    rw [marker_slots M hZ hF n] at hh
    exact hh hn
  · exact M.shiftMap_fixed hS (-1) 1
  · rw [hj]; exact (hOrd (-1)).1
  · rw [hj]; exact (hOrd (-1)).2
  · intro n
    rw [hj]
    exact hull_gap M hZ n (-1) 0 (hgap n (-1) 0 (by decide))

end ZFOrdinal
end NFUTopos
