import NFUTopos.ZFCFiniteRecursion
import NFUTopos.ZFCOrdinalShift

namespace NFUTopos
namespace ZFOrdinal
universe u
variable {W : Type u} {m : W → W → Prop}
open ZFNatural ZFFiniteRecursion ZFFormula

/-- Nonzero ordinal with no largest member. In ZFC this is precisely the
    nonzero limit-ordinal predicate, also in nonstandard models. -/
def LimitOrdinal (m : W → W → Prop) (a : W) : Prop :=
  Ordinal m a ∧ (∃ x, m x a) ∧ ∀ x, m x a → ∃ y, m y a ∧ m x y

def ordinalAtCode (i : Nat) : ZFFormula :=
  let k := i+1
  let l := i+2
  let q := i+3
  (ZFFormula.all k (.all l (.imp (.mem k i) (.imp (.mem l k) (.mem l i))))).conj
    ((ZFFormula.all k (.imp (.mem k i) (.all l (.all q (.imp (.mem l k)
      (.imp (.mem q l) (.mem q k))))))).conj
      (ZFFormula.all k (.all l (.imp (.mem k i) (.imp (.mem l i)
        ((.eq k l : ZFFormula).disj ((.mem k l : ZFFormula).disj (.mem l k))))))))

@[simp] theorem eval_ordinalAtCode (v : Nat → W) (i : Nat) :
    (ordinalAtCode i).eval m v ↔ Ordinal m (v i) := by
  have h1 : i ≠ i+1 := by omega
  have h2 : i ≠ i+2 := by omega
  have h3 : i ≠ i+3 := by omega
  have h4 : i+1 ≠ i+2 := by omega
  have h5 : i+1 ≠ i+3 := by omega
  have h6 : i+2 ≠ i+3 := by omega
  simp [ordinalAtCode,Ordinal,Transitive,update,h1,h2,h3,h4,h5,h6]

def ordinalInvariant : Invariant m where
  prop := Ordinal m
  code := ordinalAtCode
  correct := eval_ordinalAtCode

theorem successor_iterates_ordinal (h : ZFCAxioms m) {O a : W} (hO : IsOmega m O)
    (ha : Ordinal m a) (n : W) (hn : m n O) (x : W)
    (hx : Value (successorStep h) (zero h) a n x) : Ordinal m x :=
  value_invariant h (successorStep h) ordinalInvariant hO a ha
    (fun _ _ h1 h2 => successor_ordinal h1 h2) n hn x hx

def limitCode : ZFFormula := ordinalCode.conj
  ((ZFFormula.ex 1 (.mem 1 0)).conj (.all 1 (.imp (.mem 1 0)
    (.ex 2 ((.mem 2 0 : ZFFormula).conj (.mem 1 2))))))

@[simp] theorem eval_limitCode (v : Nat → W) :
    limitCode.eval m v ↔ LimitOrdinal m (v 0) := by
  simp [limitCode,LimitOrdinal,update]

/-- Every ordinal is strictly below an actual limit ordinal of the source
    model. The witness is the union of the internal range of successor
    iteration along omega, so this is not an external omega-union. -/
theorem limit_above (h : ZFCAxioms m) {O a : W} (hO : IsOmega m O) (ha : Ordinal m a) :
    ∃ b, LimitOrdinal m b ∧ m a b := by
  obtain ⟨r,hr⟩ := range_exists h (successorStep h) hO a
  obtain ⟨b,hb⟩ := h.union r
  have hord (x : W) (hx : m x r) : Ordinal m x := by
    obtain ⟨n,hn,hv⟩ := (hr x).mp hx
    exact successor_iterates_ordinal h hO ha n hn x hv
  have hclosed (x : W) (hx : m x r) : m (succ h x) r := by
    obtain ⟨n,hn,hv⟩ := (hr x).mp hx
    obtain ⟨k,hk,hks⟩ := hO.1.2 n hn
    have hsn : m (succ h n) O := (succ_unique h hks (succ_spec h n)) ▸ hk
    exact (hr _).mpr ⟨succ h n,hsn,value_next h (successorStep h) hO hn hv (succ_spec h x)⟩
  have hrb (x : W) (hx : m x r) : m x b :=
    (hb x).mpr ⟨succ h x,hclosed x hx,(succ_spec h x x).mpr (Or.inr rfl)⟩
  have horb (x : W) (hx : m x b) : Ordinal m x := by
    obtain ⟨y,hy,hxy⟩ := (hb x).mp hx
    exact member_ordinal (hord y hy) hxy
  have hab : m a b := hrb a ((hr a).mpr
    ⟨zero h,numeral_in_inductive h hO.1 0,value_zero h (successorStep h) a⟩)
  refine ⟨b,⟨?_,⟨a,hab⟩,?_⟩,hab⟩
  · refine ⟨?_,fun x hx => (horb x hx).1,?_⟩
    · intro x y hx hy
      obtain ⟨z,hz,hxz⟩ := (hb x).mp hx
      exact (hb y).mpr ⟨z,hz,(hord z hz).1 x y hxz hy⟩
    · intro x y hx hy
      exact compare h (horb x hx) (horb y hy)
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := (hb x).mp hx
    exact ⟨y,hrb y hy,hxy⟩

/-- In a limit ordinal, every successor of a member is still a member. -/
theorem limit_succ_mem (h : ZFCAxioms m) {b x : W} (hb : LimitOrdinal m b) (hx : m x b) :
    m (succ h x) b := by
  obtain ⟨y,hy,hxy⟩ := hb.2.2 x hx
  rcases successor_atMost h (member_ordinal hb.1 hy) hxy (succ_spec h x) with hlt | he
  · exact hb.1.1 y _ hy hlt
  · exact he.symm ▸ hy

/-- Every standard finite successor of a member stays below the same limit.
    The limit predicate, rather than this external iteration alone, is what
    also provides closure under internal finite iteration. -/
theorem limit_advance_mem (h : ZFCAxioms m) {b x : W} (hb : LimitOrdinal m b)
    (hx : m x b) : ∀ n : Nat, m (advance h n x) b := by
  intro n
  induction n generalizing x with
  | zero => exact hx
  | succ n ih => exact ih (limit_succ_mem h hb hx)


/-- The least limit ordinal strictly above a. For an ordinal a, this is
    the ordinary ordinal a + omega. We use the order characterization,
    avoiding any unformalized ordinal-addition operator. -/
def NextLimit (m : W → W → Prop) (a b : W) : Prop :=
  LimitOrdinal m b ∧ m a b ∧ ∀ c, LimitOrdinal m c → m a c → b = c ∨ m b c

theorem next_limit_exists (h : ZFCAxioms m) {O a : W} (hO : IsOmega m O) (ha : Ordinal m a) :
    ∃ b, NextLimit m a b := by
  obtain ⟨B,hB,haB⟩ := limit_above h hO ha
  let p := limitCode.conj (.mem 5 0)
  obtain ⟨r,hr⟩ := h.separation p (fun _ => a) 0 (succ h B)
  have hr' (x : W) : m x r ↔ AtMost m x B ∧ LimitOrdinal m x ∧ m a x := by
    simpa [p,AtMost,update,succ_spec h B x] using hr x
  have hBr : m B r := (hr' B).mpr ⟨Or.inr rfl,hB,haB⟩
  obtain ⟨b,hbr,hmin⟩ := h.foundation r ⟨B,hBr⟩
  obtain ⟨hbB,hb,hab⟩ := (hr' b).mp hbr
  refine ⟨b,hb,hab,?_⟩
  intro c hc hac
  rcases compare h hb.1 hc.1 with he | hlt | hgt
  · exact Or.inl he
  · exact Or.inr hlt
  · have hcB : AtMost m c B := by
      rcases hbB with hbB | he
      · exact Or.inl (hB.1.1 b c hbB hgt)
      · exact Or.inl (he ▸ hgt)
    exact False.elim (hmin c hgt ((hr' c).mpr ⟨hcB,hc,hac⟩))

theorem next_limit_unique {a b c : W} (h : ZFCAxioms m)
    (hb : NextLimit m a b) (hc : NextLimit m a c) : b = c := by
  rcases hb.2.2 c hc.1 hc.2.1 with he | hbc
  · exact he
  · rcases hc.2.2 b hb.1 hb.2.1 with he | hcb
    · exact he.symm
    · exact False.elim (no_self_mem h c (hc.1.1.1 b c hbc hcb))

/-- A sequence of actual internal limit ordinals, constructed externally
    only as a seed for finite satisfiability. Each value is an element of
    the same model of ZFC. -/
noncomputable def limitSeed (h : ZFCAxioms m) {O : W} (hO : IsOmega m O) :
    Nat → {x : W // LimitOrdinal m x ∧ m O x}
  | 0 => ⟨Classical.choose (limit_above h hO (omega_ordinal h hO)),
      Classical.choose_spec (limit_above h hO (omega_ordinal h hO))⟩
  | n+1 =>
    let a := limitSeed h hO n
    let hex := limit_above h hO a.property.1.1
    let b := Classical.choose hex
    let hb := Classical.choose_spec hex
    ⟨b,hb.1,hb.1.1.1 a.val O hb.2 a.property.2⟩

theorem limitSeed_mem (h : ZFCAxioms m) {O : W} (hO : IsOmega m O) (i j : Nat) (hij : i < j) :
    m (limitSeed h hO i).val (limitSeed h hO j).val := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    have hstep : m (limitSeed h hO j).val (limitSeed h hO (j+1)).val :=
      (Classical.choose_spec (limit_above h hO (limitSeed h hO j).property.1.1)).2
    by_cases he : i = j
    · exact he.symm ▸ hstep
    · exact (limitSeed h hO (j+1)).property.1.1.1 _ _ hstep (ih i (by omega))

inductive LimitTest where
  | isLimit
  | aboveOmega

def limitTestCode : LimitTest → ZFFormula
  | .isLimit => limitCode
  | .aboveOmega => .mem 2 0

abbrev LimitReq := EMRequirement MarkerTest LimitTest Unit

def limitFixedOnly : List LimitReq → List MarkerReq
  | [] => []
  | .fixed t :: rs => .fixed t :: limitFixedOnly rs
  | _ :: rs => limitFixedOnly rs

theorem limitFixedOnly_mem (rs : List LimitReq) (t : MarkerTest)
    (ht : EMRequirement.fixed t ∈ rs) : EMRequirement.fixed t ∈ limitFixedOnly rs := by
  induction rs with
  | nil => simp at ht
  | cons r rs ih =>
    simp only [List.mem_cons] at ht
    rcases ht with e | ht
    · subst r; simp [limitFixedOnly]
    · have hh := ih ht
      cases r <;> simp_all [limitFixedOnly]

/-- Finite seed for genuine limit ordinals plus the nonstandard marker. -/
theorem limit_seed_exists {W : Type} {m : W → W → Prop} (h : ZFCAxioms m) (rs : List LimitReq) :
    ∃ (fixed : Nat → W) (seed : Nat → W),
      (∀ c, EMRequirement.fixed c ∈ rs → (markerCode c).eval m fixed) ∧
      (∀ a i, EMRequirement.unary a i ∈ rs → ∀ n,
        (limitTestCode a).eval m (fun k => if k = 0 then seed n else fixed k)) ∧
      (∀ b i j (hh : i < j), EMRequirement.binary b i j hh ∈ rs → ∀ n l, n < l →
        (chainCode b).eval m (fun k => if k = 0 then seed n else if k = 1 then seed l else fixed k)) := by
  let rs' : List MarkerReq := .fixed .omega :: limitFixedOnly rs
  obtain ⟨v,_,hv,_,_⟩ := marker_seed_exists h rs'
  let O := v 2
  have hO : IsOmega m O := by
    have hh := hv .omega (by simp [rs'])
    simpa [markerCode,O,update] using hh
  let s := limitSeed h hO
  refine ⟨v,fun n => (s n).val,?_,?_,?_⟩
  · intro c hc
    exact hv c (by simp [rs',limitFixedOnly_mem rs c hc])
  · intro t i _ n
    cases t with
    | isLimit => simpa [limitTestCode] using (s n).property.1
    | aboveOmega => simpa [limitTestCode,O] using (s n).property.2
  · intro b i j hij _ n l hnl
    simpa [chainCode,s] using limitSeed_mem h hO n l hnl

/-- Nonstandard model of ZFC with an integer-indexed chain of genuine
    infinite limit ordinals and its term-hull shift. -/
theorem exists_limit_shift_hull (h : HasZFCModel) :
    ∃ V : Type, ∃ M : EMData V, ZFCAxioms M.hmem ∧ M.ShiftInvariant ∧
      (∀ t, (EMRequirement.fixedTest (markerCode t)).Holds M) ∧
      (∀ i, LimitOrdinal M.hmem (M.indIn i) ∧ M.hmem (M.fixedIn 2) (M.indIn i)) ∧
      (∀ i j, i < j → M.hmem (M.indIn i) (M.indIn j)) := by
  classical
  obtain ⟨W,m,hm⟩ := h
  let z := Classical.choice hm.nonempty
  obtain ⟨V,M,hM,hs,hfixed,hunary,hchain⟩ :=
    EMRequirement.combined_compactness m hm z markerCode limitTestCode chainCode (limit_seed_exists hm)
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
    exact ⟨by simpa [limitTestCode] using lift _ (hunary .isLimit i),
      by simpa [limitTestCode] using lift _ (hunary .aboveOmega i)⟩
  · intro i j hij
    have hh := hchain () i j hij
    simpa [EMRequirement.binaryTest,EMConstraint.Holds,chainCode,EMData.hmem,EMData.indIn,EMData.termIn] using hh

/-- If the original ordinal is below a limit then its next limit is at
    most that bound, and is strictly below any larger ordinal. -/
theorem next_limit_below {a b c d : W} (hb : NextLimit m a b) (hc : LimitOrdinal m c)
    (hd : Ordinal m d) (hac : m a c) (hcd : m c d) : m b d := by
  rcases hb.2.2 c hc hac with e | hbc
  · exact e.symm ▸ hcd
  · exact hd.1 c b hcd hbc

/-- Full spacing in the order-theoretic form used by the rank construction:
    delta = j(alpha), beta is its next limit, gamma the next limit of beta,
    and gamma < alpha. These correspond to delta+omega and delta+omega*2.
    No ordinal addition or rank hierarchy is silently assumed here. -/
theorem exists_spaced_limit_shift (h : HasZFCModel) :
    ∃ W : Type, ∃ m : W → W → Prop, ∃ hZ : ZFCAxioms m,
      ∃ j : EMData.MemAutomorphism W m, ∃ O c alpha beta gamma : W,
      IsOmega m O ∧ m c O ∧ (∀ n, c ≠ numeral hZ n) ∧ j.toFun c = c ∧
      LimitOrdinal m alpha ∧ LimitOrdinal m (j.toFun alpha) ∧ m O (j.toFun alpha) ∧
      NextLimit m (j.toFun alpha) beta ∧ NextLimit m beta gamma ∧ m gamma alpha := by
  obtain ⟨V,M,hZ,hS,hF,hLim,hchain⟩ := exists_limit_shift_hull h
  let j := M.automorphism hS (-3)
  let alpha := M.indIn 0
  let delta := M.indIn (-3)
  have hj : j.toFun alpha = delta := by
    change M.shiftMap (-3) (M.indIn 0) = M.indIn (-3)
    simpa using M.shiftMap_ind hS (-3) 0
  have hO : IsOmega M.hmem (M.fixedIn 2) := by
    simpa [markerCode,update] using marker_hull_eval M hF .omega
  obtain ⟨beta,hbeta⟩ := next_limit_exists hZ hO (hLim (-3)).1.1
  obtain ⟨gamma,hgamma⟩ := next_limit_exists hZ hO hbeta.1.1
  have hbmid : M.hmem beta (M.indIn (-1)) := next_limit_below hbeta
    (hLim (-2)).1 (hLim (-1)).1.1 (hchain (-3) (-2) (by decide)) (hchain (-2) (-1) (by decide))
  have hga : M.hmem gamma alpha := next_limit_below hgamma
    (hLim (-1)).1 (hLim 0).1.1 hbmid (hchain (-1) 0 (by decide))
  refine ⟨M.Hull,M.hmem,hZ,j,M.fixedIn 2,M.fixedIn 1,alpha,beta,gamma,hO,?_,?_,?_,(hLim 0).1,?_,?_,?_,hgamma,hga⟩
  · exact marker_hull_eval M hF .member
  · intro n hn
    have hh := marker_hull_eval M hF (.avoid n)
    change M.fixedIn 1 ≠ M.fixedIn (n+3) at hh
    rw [marker_slots M hZ hF n] at hh
    exact hh hn
  · exact M.shiftMap_fixed hS (-3) 1
  · rw [hj]; exact (hLim (-3)).1
  · rw [hj]; exact (hLim (-3)).2
  · rw [hj]; exact hbeta

end ZFOrdinal
end NFUTopos
