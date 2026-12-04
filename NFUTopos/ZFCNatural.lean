import NFUTopos.EMFinite

namespace NFUTopos
universe u

namespace ZFNatural
variable {W : Type u} (m : W → W → Prop)

def IsEmpty (x : W) : Prop := ∀ z, ¬ m z x
def IsSucc (x y : W) : Prop := ∀ z, m z y ↔ m z x ∨ z = x
def IsInductive (a : W) : Prop :=
  (∃ e, m e a ∧ IsEmpty m e) ∧ ∀ x, m x a → ∃ y, m y a ∧ IsSucc m x y
def IsOmega (a : W) : Prop := IsInductive m a ∧
  ∀ b, IsInductive m b → ∀ x, m x a → m x b

-- Fixed variable names for a standalone formula. The only free name is 0.
def inductiveCode : ZFFormula :=
  (ZFFormula.ex 1 ((ZFFormula.mem 1 0).conj (.all 2 ((.mem 2 1 : ZFFormula).neg)))).conj
  (.all 1 (.imp (.mem 1 0) (ZFFormula.ex 2 ((ZFFormula.mem 2 0).conj
    (.all 3 ((.mem 3 2 : ZFFormula).iff ((.mem 3 1 : ZFFormula).disj (.eq 3 1))))))))

@[simp] theorem eval_inductiveCode (v : Nat → W) :
    inductiveCode.eval m v ↔ IsInductive m (v 0) := by
  simp [inductiveCode,IsInductive,IsEmpty,IsSucc,update]

-- Name 0 is the test element. Name 4 is a quantified candidate inductive
-- set; inst1 performs capture-free substitution into inductiveCode.
def allInductiveCode : ZFFormula :=
  .all 4 (.imp (ZFCode.inst1 inductiveCode 0 4) (.mem 0 4))

@[simp] theorem eval_allInductiveCode (v : Nat → W) :
    allInductiveCode.eval m v ↔ ∀ b, IsInductive m b → m (v 0) b := by
  simp [allInductiveCode,update]

-- The second conjunct says that a set is included in every inductive set.
def omegaCode : ZFFormula := inductiveCode.conj
  (.all 1 (.imp (ZFCode.inst1 inductiveCode 0 1)
    (.all 2 (.imp (.mem 2 0) (.mem 2 1)))))

@[simp] theorem eval_omegaCode (v : Nat → W) :
    omegaCode.eval m v ↔ IsOmega m (v 0) := by
  simp [omegaCode,IsOmega,update]

variable {m}

theorem empty_unique (h : ZFCAxioms m) {x y : W}
    (hx : IsEmpty m x) (hy : IsEmpty m y) : x = y := by
  apply h.extensionality
  intro z
  exact ⟨fun h => False.elim (hx z h),fun h => False.elim (hy z h)⟩

theorem succ_unique (h : ZFCAxioms m) {x y z : W}
    (hy : IsSucc m x y) (hz : IsSucc m x z) : y = z := by
  apply h.extensionality
  intro a
  exact (hy a).trans (hz a).symm

theorem succ_exists (h : ZFCAxioms m) (x : W) : ∃ y, IsSucc m x y := by
  obtain ⟨s,hs⟩ := h.pairing x x
  obtain ⟨a,ha⟩ := h.pairing x s
  obtain ⟨y,hy⟩ := h.union a
  refine ⟨y,?_⟩
  intro z
  constructor
  · intro hz
    obtain ⟨u,hu,hzu⟩ := (hy z).mp hz
    rcases (ha u).mp hu with rfl | rfl
    · exact Or.inl hzu
    · exact Or.inr (by simpa using (hs z).mp hzu)
  · intro hz
    apply (hy z).mpr
    rcases hz with hz | rfl
    · exact ⟨x,(ha x).mpr (Or.inl rfl),hz⟩
    · exact ⟨s,(ha s).mpr (Or.inr rfl),(hs z).mpr (Or.inl rfl)⟩

theorem no_self_mem (h : ZFCAxioms m) (x : W) : ¬ m x x := by
  intro hx
  obtain ⟨s,hs⟩ := h.pairing x x
  have hxS : m x s := (hs x).mpr (Or.inl rfl)
  obtain ⟨y,hy,hymin⟩ := h.foundation s ⟨x,hxS⟩
  have e : y = x := by simpa using (hs y).mp hy
  subst y
  exact hymin x hx hxS

/-- The least inductive set is obtained by a single actual pure-formula
    Separation instance, not by unrestricted external separation. -/
theorem omega_exists (h : ZFCAxioms m) : ∃ a, IsOmega m a := by
  obtain ⟨I,hI⟩ := h.infinity
  have hi : IsInductive m I := hI
  obtain ⟨O,hO⟩ := h.separation allInductiveCode (fun _ => I) 0 I
  have ho (x : W) : m x O ↔ m x I ∧ ∀ b, IsInductive m b → m x b := by
    simpa [update] using hO x
  obtain ⟨e,he,hee⟩ := hi.1
  have hE (b : W) (hb : IsInductive m b) : m e b := by
    obtain ⟨f,hf,hfe⟩ := hb.1
    rw [empty_unique h hee hfe]
    exact hf
  have hind : IsInductive m O := by
    refine ⟨⟨e,(ho e).mpr ⟨he,hE⟩,hee⟩,?_⟩
    intro x hx
    have hxI := (ho x).mp hx
    obtain ⟨y,hy,hys⟩ := hi.2 x hxI.1
    refine ⟨y,(ho y).mpr ⟨hy,?_⟩,hys⟩
    intro b hb
    obtain ⟨z,hz,hzs⟩ := hb.2 x (hxI.2 b hb)
    rw [succ_unique h hys hzs]
    exact hz
  exact ⟨O,hind,fun b hb x hx => ((ho x).mp hx).2 b hb⟩

theorem omega_unique (h : ZFCAxioms m) {a b : W}
    (ha : IsOmega m a) (hb : IsOmega m b) : a = b := by
  apply h.extensionality
  intro x
  exact ⟨ha.2 b hb.1 x,hb.2 a ha.1 x⟩

/-- Standard numerals in an arbitrary (possibly externally ill-founded)
    model of ZFC, constructed by external recursion. -/
noncomputable def zero (h : ZFCAxioms m) : W := Classical.choose h.empty
noncomputable def succ (h : ZFCAxioms m) (x : W) : W := Classical.choose (succ_exists h x)
noncomputable def numeral (h : ZFCAxioms m) : Nat → W :=
  Nat.rec (zero h) (fun _ x => succ h x)

theorem zero_spec (h : ZFCAxioms m) : IsEmpty m (zero h) := Classical.choose_spec h.empty
theorem succ_spec (h : ZFCAxioms m) (x : W) : IsSucc m x (succ h x) :=
  Classical.choose_spec (succ_exists h x)

@[simp] theorem numeral_zero (h : ZFCAxioms m) : numeral h 0 = zero h := rfl
@[simp] theorem numeral_succ (h : ZFCAxioms m) (n : Nat) : numeral h (n+1) = succ h (numeral h n) := rfl

theorem numeral_in_inductive (h : ZFCAxioms m) {a : W} (ha : IsInductive m a) (n : Nat) :
    m (numeral h n) a := by
  induction n with
  | zero =>
    obtain ⟨e,he,hee⟩ := ha.1
    rw [numeral_zero,empty_unique h (zero_spec h) hee]
    exact he
  | succ n ih =>
    obtain ⟨s,hs,hss⟩ := ha.2 _ ih
    rw [numeral_succ,succ_unique h (succ_spec h _) hss]
    exact hs

theorem numeral_mem (h : ZFCAxioms m) (i j : Nat) (hij : i < j) :
    m (numeral h i) (numeral h j) := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    rw [numeral_succ]
    apply (succ_spec h _ _).mpr
    by_cases e : i = j
    · exact Or.inr (congrArg (numeral h) e)
    · exact Or.inl (ih i (by omega))

theorem numeral_injective (h : ZFCAxioms m) : Function.Injective (numeral h) := by
  intro i j he
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hm := numeral_mem h i j hij
    rw [he] at hm
    exact no_self_mem h _ hm
  · have hm := numeral_mem h j i hji
    rw [he] at hm
    exact no_self_mem h _ hm

/-- Arbitrarily large finite fragments of the omega-nonstandardness condition
    are already realizable in every ZFC model. -/
theorem finite_nonstandard_seed (h : ZFCAxioms m) (ns : Finset Nat) :
    ∃ O c, IsOmega m O ∧ m c O ∧ ∀ n ∈ ns, c ≠ numeral h n := by
  obtain ⟨O,hO⟩ := omega_exists h
  let k := ns.sup id + 1
  refine ⟨O,numeral h k,hO,numeral_in_inductive h hO.1 k,?_⟩
  intro n hn he
  have hh : n ≤ ns.sup id := Finset.le_sup (f := id) hn
  have eq := numeral_injective h he
  omega

end ZFNatural
end NFUTopos

namespace NFUTopos
namespace ZFNatural

/-- Fixed slots 1 and 2 name the nonstandard marker and omega; slot n+3
    names the n-th standard numeral. Slot 0 is the Skolem default. -/
inductive MarkerTest where
  | omega
  | member
  | zero
  | step : Nat → MarkerTest
  | avoid : Nat → MarkerTest

def markerCode : MarkerTest → ZFFormula
  | .omega => ZFCode.inst1 omegaCode 0 2
  | .member => .mem 1 2
  | .zero => .all 0 ((.mem 0 3 : ZFFormula).neg)
  | .step n => .all 0 ((.mem 0 (n+4) : ZFFormula).iff
      ((.mem 0 (n+3) : ZFFormula).disj (.eq 0 (n+3))))
  | .avoid n => (.eq 1 (n+3) : ZFFormula).neg

abbrev MarkerReq := EMRequirement MarkerTest _root_.Empty Unit

def noUnary (x : _root_.Empty) : ZFFormula := nomatch x
def chainCode (_ : Unit) : ZFFormula := .mem 0 1

noncomputable def markerVal {W : Type} {m : W → W → Prop} (h : ZFCAxioms m) (O c : W) : Nat → W :=
  fun k => if k = 1 then c else if k = 2 then O else numeral h (k-3)

@[simp] theorem markerVal_one {W : Type} {m : W → W → Prop} (h : ZFCAxioms m) (O c : W) :
    markerVal h O c 1 = c := by simp [markerVal]
@[simp] theorem markerVal_two {W : Type} {m : W → W → Prop} (h : ZFCAxioms m) (O c : W) :
    markerVal h O c 2 = O := by simp [markerVal]
@[simp] theorem markerVal_num {W : Type} {m : W → W → Prop} (h : ZFCAxioms m) (O c : W) (n : Nat) :
    markerVal h O c (n+3) = numeral h n := by
  have h1 : n+3 ≠ 1 := by omega
  have h2 : n+3 ≠ 2 := by omega
  simp [markerVal,h1,h2]

def avoidIndices : List MarkerReq → List Nat
  | [] => []
  | .fixed (.avoid n) :: rs => n :: avoidIndices rs
  | _ :: rs => avoidIndices rs

theorem avoidIndices_mem (rs : List MarkerReq) (n : Nat)
    (h : EMRequirement.fixed (.avoid n) ∈ rs) : n ∈ avoidIndices rs := by
  induction rs with
  | nil => simp at h
  | cons r rs ih =>
    simp only [List.mem_cons] at h
    rcases h with h | h
    · subst r; simp [avoidIndices]
    · have hh := ih h
      cases r with
      | shift q => exact hh
      | unary a i => exact hh
      | binary b i j hij => exact hh
      | fixed c => cases c <;> simp_all [avoidIndices]

/-- A full finite witness construction for nonstandard omega and an ordered
    membership chain. The chain here consists of standard finite ordinals;
    replacing it by spaced infinite limit ordinals is still necessary for
    the target rank construction. -/
theorem marker_seed_exists {W : Type} {m : W → W → Prop} (h : ZFCAxioms m)
    (rs : List MarkerReq) : ∃ (fixed : Nat → W) (seed : Nat → W),
      (∀ c, EMRequirement.fixed c ∈ rs → (markerCode c).eval m fixed) ∧
      (∀ a i, EMRequirement.unary a i ∈ rs → ∀ n,
        (noUnary a).eval m (fun k => if k = 0 then seed n else fixed k)) ∧
      (∀ b i j (hh : i < j), EMRequirement.binary b i j hh ∈ rs → ∀ n l, n < l →
        (chainCode b).eval m (fun k => if k = 0 then seed n else if k = 1 then seed l else fixed k)) := by
  classical
  obtain ⟨O,c,hO,hc,havoid⟩ := finite_nonstandard_seed h (avoidIndices rs).toFinset
  let v := markerVal h O c
  refine ⟨v,numeral h,?_,?_,?_⟩
  · intro t ht
    cases t with
    | omega => simpa [markerCode,v,update] using hO
    | member => simpa [markerCode,v] using hc
    | zero => simpa [markerCode,v,update,IsEmpty] using zero_spec h
    | step n =>
      have h3 : n+3 ≠ 0 := by omega
      have h4 : n+4 ≠ 0 := by omega
      have he : n+4 = (n+1)+3 := by omega
      simpa [markerCode,v,update,h3,h4,he,IsSucc] using succ_spec h (numeral h n)
    | avoid n =>
      have hn := avoidIndices_mem rs n ht
      have hh := havoid n (by simpa using hn)
      simpa [markerCode,v] using hh
  · intro a
    exact nomatch a
  · intro b i j hij hb n l hnl
    simpa [chainCode] using numeral_mem h n l hnl

/-- A concrete consequence of the combined compactness theorem: a model of
    ZFC with nonstandard omega and a membership-shifting term automorphism
    can be obtained from any source ZFC model, at the model-existence level.
    This does NOT yet give the required spacing of infinite limit ordinals. -/
theorem exists_marker_shift_hull (h : HasZFCModel) :
    ∃ V : Type, ∃ (M : EMData V), ZFCAxioms M.hmem ∧
      M.ShiftInvariant ∧
      (∀ t, (EMRequirement.fixedTest (markerCode t)).Holds M) ∧
      (∀ i j, i < j → M.hmem (M.indIn i) (M.indIn j)) := by
  classical
  obtain ⟨W,m,hm⟩ := h
  let z := Classical.choice hm.nonempty
  obtain ⟨V,M,hM,hs,hfixed,_,hchain⟩ :=
    EMRequirement.combined_compactness m hm z markerCode noUnary chainCode (marker_seed_exists hm)
  refine ⟨V,M,M.hull_zfc hM,hs,hfixed,?_⟩
  intro i j hij
  have hh := hchain () i j hij
  simpa [EMRequirement.binaryTest,EMConstraint.Holds,chainCode,EMData.hmem,EMData.indIn,EMData.termIn] using hh

end ZFNatural
end NFUTopos

namespace NFUTopos
namespace ZFNatural

/-- Move fixed-constant requirements to the elementary hull. -/
theorem marker_hull_eval {W : Type} (M : EMData W)
    (h : ∀ t, (EMRequirement.fixedTest (markerCode t)).Holds M) (t : MarkerTest) :
    (markerCode t).eval M.hmem M.fixedIn := by
  apply (M.elementary _ _).mpr
  exact h t

/-- The fixed numeral slots are the actual standard numerals of the hull,
    not arbitrary constants allowed to repeat or denote nonstandard numbers. -/
theorem marker_slots {W : Type} (M : EMData W) (hZ : ZFCAxioms M.hmem)
    (h : ∀ t, (EMRequirement.fixedTest (markerCode t)).Holds M) (n : Nat) :
    M.fixedIn (n+3) = numeral hZ n := by
  induction n with
  | zero =>
    apply empty_unique hZ
    · have he := marker_hull_eval M h .zero
      simpa [markerCode,update,IsEmpty] using he
    · exact zero_spec hZ
  | succ n ih =>
    have hs := marker_hull_eval M h (.step n)
    have h3 : n+3 ≠ 0 := by omega
    have h4 : n+4 ≠ 0 := by omega
    have he : n+4 = (n+1)+3 := by omega
    have hstep : IsSucc M.hmem (M.fixedIn (n+3)) (M.fixedIn ((n+1)+3)) := by
      simpa [markerCode,update,IsSucc,h3,h4,he] using hs
    rw [ih] at hstep
    exact succ_unique hZ hstep (succ_spec hZ _)

/-- Nonstandard omega and a nonidentity membership automorphism, now without
    assuming any shift-invariance or marker hypothesis at the input.
    This is strictly weaker than the rank-spaced model required by the final
    target. The statement uses the actual least inductive set of the model. -/
theorem exists_nonstandard_automorphism (h : HasZFCModel) :
    ∃ W : Type, ∃ m : W → W → Prop, ∃ hZ : ZFCAxioms m,
      ∃ j : EMData.MemAutomorphism W m, ∃ O c : W,
      IsOmega m O ∧ m c O ∧ (∀ n, c ≠ numeral hZ n) ∧ j.toFun c = c ∧
      (∃ x, m (j.toFun x) x) := by
  obtain ⟨V,M,hZ,hS,hF,hC⟩ := exists_marker_shift_hull h
  let j := M.automorphism hS (-1)
  refine ⟨M.Hull,M.hmem,hZ,j,M.fixedIn 2,M.fixedIn 1,?_,?_,?_,?_,?_⟩
  · have hh := marker_hull_eval M hF .omega
    simpa [markerCode,update] using hh
  · exact marker_hull_eval M hF .member
  · intro n hn
    have hh := marker_hull_eval M hF (.avoid n)
    change M.fixedIn 1 ≠ M.fixedIn (n+3) at hh
    rw [marker_slots M hZ hF n] at hh
    exact hh hn
  · exact M.shiftMap_fixed hS (-1) 1
  · refine ⟨M.indIn 0,?_⟩
    change M.hmem (M.shiftMap (-1) (M.indIn 0)) (M.indIn 0)
    rw [M.shiftMap_ind hS]
    exact hC (-1) 0 (by decide)

end ZFNatural
end NFUTopos
