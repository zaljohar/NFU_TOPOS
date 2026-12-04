import NFUTopos.ZFCFiniteRecursion
import NFUTopos.ZFCDefinableCut

namespace NFUTopos
namespace ZFPowerStages
universe u
variable {W : Type u} {m : W → W → Prop}
open ZFNatural ZFOrdinal ZFFiniteRecursion ZFFormula

/-- Monotonicity of the actual internal finite powerset computation.
    First prove transitivity of every edge value of a fixed run, using
    internal induction on the index, not external recursion. -/
def edgeTransCode : ZFFormula := .all 3 (.imp (edgeCode 1 0 3) (transitiveAtCode 3))

@[simp] theorem eval_edgeTransCode (v : Nat → W) :
    edgeTransCode.eval m v ↔ ∀ x, Edge m (v 1) (v 0) x → Transitive m x := by
  simp [edgeTransCode,update]

theorem run_transitive (h : ZFCAxioms m) {O a n g : W} (hO : IsOmega m O)
    (ha : Transitive m a) (hn : m n O) (hg : Run (powersetStep h) (zero h) a n g) :
    ∀ i, m i O → ∀ x, Edge m g i x → Transitive m x := by
  let v : Nat → W := fun _ => g
  have hv (i : W) : edgeTransCode.eval m (update v 0 i) ↔
      ∀ x, Edge m g i x → Transitive m x := by simp [v,update]
  have hb : edgeTransCode.eval m (update v 0 (zero h)) := by
    apply (hv _).mpr
    intro x hx
    obtain ⟨y,_,hu⟩ := hg.2.1 (zero h) (hg.2.2.1 _ _ hg.1)
    have e := (hu x hx).trans (hu a hg.1).symm
    exact e.symm ▸ ha
  have hs (i : W) (_ : m i O) (ih : edgeTransCode.eval m (update v 0 i)) :
      edgeTransCode.eval m (update v 0 (succ h i)) := by
    apply (hv _).mpr
    intro x hx
    have hi := predecessor_below h (omega_member_ordinal h hO n hn) (hg.2.2.1 _ _ hx)
    obtain ⟨y,hy,_⟩ := hg.2.1 i (Or.inl hi)
    exact transitive_power ((hv i).mp ih y hy) (hg.2.2.2 i (succ h i) y x hi (succ_spec h i) hy hx)
  intro i hi
  exact (hv i).mp (formula_induction h hO edgeTransCode v 0 hb hs i hi)

def subsetCode (a b : Nat) : ZFFormula :=
  let k := max a b + 1
  .all k (.imp (.mem k a) (.mem k b))

@[simp] theorem eval_subsetCode (v : Nat → W) (a b : Nat) :
    (subsetCode a b).eval m v ↔ ZFOrdinal.Subset m (v a) (v b) := by
  have ha : a ≠ max a b + 1 := by omega
  have hb : b ≠ max a b + 1 := by omega
  simp [subsetCode,ZFOrdinal.Subset,update,ha,hb]

-- Fixed names: 0 = upper index, 1 = graph; 2 = lower index,
-- 3 = lower value, 4 = upper value.
def monotoneCode : ZFFormula := .all 2 (.all 3 (.all 4
  (.imp ((.mem 2 0 : ZFFormula).disj (.eq 2 0))
    (.imp (edgeCode 1 2 3) (.imp (edgeCode 1 0 4) (subsetCode 3 4))))))

@[simp] theorem eval_monotoneCode (v : Nat → W) :
    monotoneCode.eval m v ↔ ∀ i x y, AtMost m i (v 0) →
      Edge m (v 1) i x → Edge m (v 1) (v 0) y → ZFOrdinal.Subset m x y := by
  simp [monotoneCode,AtMost,update]

theorem run_monotone (h : ZFCAxioms m) {O a n g : W} (hO : IsOmega m O)
    (ha : Transitive m a) (hn : m n O) (hg : Run (powersetStep h) (zero h) a n g) :
    ∀ j, m j O → ∀ i x y, AtMost m i j → Edge m g i x → Edge m g j y → ZFOrdinal.Subset m x y := by
  let v : Nat → W := fun _ => g
  have hv (j : W) : monotoneCode.eval m (update v 0 j) ↔
      ∀ i x y, AtMost m i j → Edge m g i x → Edge m g j y → ZFOrdinal.Subset m x y := by
    simp [v,update]
  have same {i x y : W} (hx : Edge m g i x) (hy : Edge m g i y) : ZFOrdinal.Subset m x y := by
    obtain ⟨z,_,hu⟩ := hg.2.1 i (hg.2.2.1 _ _ hx)
    have e := (hu x hx).trans (hu y hy).symm
    intro w hw
    exact e ▸ hw
  have hb : monotoneCode.eval m (update v 0 (zero h)) := by
    apply (hv _).mpr
    intro i x y hi hx hy
    have e : i = zero h := hi.elim (fun hh => False.elim (zero_spec h i hh)) id
    subst i
    exact same hx hy
  have hs (j : W) (hjO : m j O) (ih : monotoneCode.eval m (update v 0 j)) :
      monotoneCode.eval m (update v 0 (succ h j)) := by
    apply (hv _).mpr
    intro i x y hi hx hy
    rcases hi with hi | he
    · have hj := predecessor_below h (omega_member_ordinal h hO n hn) (hg.2.2.1 _ _ hy)
      obtain ⟨z,hz,_⟩ := hg.2.1 j (Or.inl hj)
      have hsub := (hv j).mp ih i x z ((succ_spec h j i).mp hi) hx hz
      have hzy := subset_power (run_transitive h hO ha hn hg j hjO z hz)
        (hg.2.2.2 j (succ h j) z y hj (succ_spec h j) hz hy)
      exact fun w hw => hzy w (hsub w hw)
    · subst i
      exact same hx hy
  intro j hj
  exact (hv j).mp (formula_induction h hO monotoneCode v 0 hb hs j hj)

/-- Values from different finite witnesses are monotone on the internal
    natural ordering. Agreement of runs is used to move the lower value
    into the computation through the upper endpoint. -/
theorem value_monotone (h : ZFCAxioms m) {O a i j x y : W} (hO : IsOmega m O)
    (ha : Transitive m a) (hiO : m i O) (hjO : m j O) (hij : AtMost m i j)
    (hx : Value (powersetStep h) (zero h) a i x) (hy : Value (powersetStep h) (zero h) a j y) :
    ZFOrdinal.Subset m x y := by
  obtain ⟨g,hg,hgx⟩ := hx
  obtain ⟨q,hq,hqy⟩ := hy
  obtain ⟨z,hz,_⟩ := hq.2.1 i hij
  have e := run_agree h (powersetStep h) hO hiO hjO hg hq i hiO x z hgx hz
  exact e.symm ▸ run_monotone h hO ha hjO hq j hjO i z y hij hz hqy

/-- First-order stage membership, with the input index in slot 0 and the
    member in slot 1. The base and zero are the fixed high parameters 11
    and 12. Its meaning is membership in the unique iterated powerset. -/
def stageCode (S : Step m) : ZFFormula := .ex 2
  ((ZFCode.inst2 (valueCode S) 0 4 0 2).conj (.mem 1 2))

@[simp] theorem eval_stageCode (S : Step m) (v : Nat → W) :
    (stageCode S).eval m v ↔ ∃ y, Value S (v 12) (v 11) (v 0) y ∧ m (v 1) y := by
  simp [stageCode,ZFCode.params,ZFCode.high,update]

def StageMember (h : ZFCAxioms m) (a i x : W) : Prop :=
  ∃ y, Value (powersetStep h) (zero h) a i y ∧ m x y

theorem stageMember_mono (h : ZFCAxioms m) {O a : W} (hO : IsOmega m O) (ha : Transitive m a) :
    ∀ i j, m i O → m j O → AtMost m i j → ∀ x, StageMember h a i x → StageMember h a j x := by
  intro i j hi hj hij x hx
  obtain ⟨y,hy,hxy⟩ := hx
  obtain ⟨z,hz,_⟩ := value_exists_unique h (powersetStep h) hO a j hj
  exact ⟨z,hz,value_monotone h hO ha hi hj hij hy hz x hxy⟩

/-- Supply a concrete definable monotone stage family to the existing
    overspill interface. At this point no rank hierarchy is assumed.
    A later model construction must show that the carrier contains the
    relevant iterates and that the base contains the shifted set universe. -/
noncomputable def powersetRankCut (h : ZFCAxioms m) {O c U a : W} (hO : IsOmega m O)
    (hc : m c O) (hcns : ∀ n, c ≠ numeral h n) (ha : Transitive m a) :
    RankCut (ZFDefinableCut.Carrier m U) (ZFDefinableCut.Carrier m O) := by
  let v : Nat → W := fun i => if i = 12 then zero h else a
  have he (i x : W) : ZFDefinableCut.Stage (m := m) (stageCode (powersetStep h)) v i x ↔
      StageMember h a i x := by simp [ZFDefinableCut.Stage,v,StageMember,update]
  apply ZFDefinableCut.toRankCut h hO hc hcns (stageCode (powersetStep h)) v
  intro i j hi hj hij x hx
  apply (he j x).mpr
  exact stageMember_mono h hO ha i j hi hj (hij.elim Or.inr Or.inl) x ((he i x).mp hx)


/-- A suitable carrier can be described without mentioning rank or ordinal
    arithmetic at all. The conditions below are internal first-order ones. -/
def Closed (m : W → W → Prop) (a : W) : Prop :=
  Transitive m a ∧
  (∀ x y p, m x a → m y a → IsPair m x y p → m p a) ∧
  ∀ x p, m x a → IsPower m x p → m p a

def closedCode : ZFFormula := (transitiveAtCode 0).conj
  ((ZFFormula.all 1 (.all 2 (.all 3 (.imp (.mem 1 0) (.imp (.mem 2 0)
    (.imp (pairCode 1 2 3) (.mem 3 0))))))).conj
      (.all 1 (.all 2 (.imp (.mem 1 0) (.imp (powerCode 1 2) (.mem 2 0))))))

@[simp] theorem eval_closedCode (v : Nat → W) :
    closedCode.eval m v ↔ Closed m (v 0) := by
  simp [closedCode,Closed,update]

theorem succ_in_omega (h : ZFCAxioms m) {O n : W} (hO : IsOmega m O) (hn : m n O) : m (succ h n) O := by
  obtain ⟨k,hk,hks⟩ := hO.1.2 n hn
  exact (succ_unique h hks (succ_spec h n)) ▸ hk

/-- Union of the INTERNAL range of the finite powerset iteration gives a
    transitive set, closed under pairing and powersets of its members,
    and containing the starting transitive set as an element.
    This theorem uses the ZFC Replacement instance in range_exists. -/
theorem closed_hull_exists (h : ZFCAxioms m) {O a : W} (hO : IsOmega m O)
    (ha : Transitive m a) : ∃ b, Closed m b ∧ m a b := by
  obtain ⟨r,hr⟩ := range_exists h (powersetStep h) hO a
  obtain ⟨b,hb⟩ := h.union r
  have hrtr (x : W) (hx : m x r) : Transitive m x := by
    obtain ⟨n,hn,hv⟩ := (hr x).mp hx
    exact power_iterates_transitive h hO ha n hn x hv
  have hrpow (x y : W) (hx : m x r) (hy : IsPower m x y) : m y r := by
    obtain ⟨n,hn,hv⟩ := (hr x).mp hx
    exact (hr y).mpr ⟨succ h n,succ_in_omega h hO hn,
      value_next h (powersetStep h) hO hn hv hy⟩
  have hrb (x : W) (hx : m x r) : m x b := by
    obtain ⟨y,hy⟩ := h.power x
    exact (hb x).mpr ⟨y,hrpow x y hx hy,(hy x).mpr (fun z hz => hz)⟩
  refine ⟨b,⟨?_,?_,?_⟩,hrb a ((hr a).mpr
    ⟨zero h,numeral_in_inductive h hO.1 0,value_zero h (powersetStep h) a⟩)⟩
  · intro x y hx hy
    obtain ⟨z,hz,hxz⟩ := (hb x).mp hx
    exact (hb y).mpr ⟨z,hz,hrtr z hz x y hxz hy⟩
  · intro x y p hx hy hp
    obtain ⟨u,hu,hxu⟩ := (hb x).mp hx
    obtain ⟨v,hv,hyv⟩ := (hb y).mp hy
    obtain ⟨i,hi,huv⟩ := (hr u).mp hu
    obtain ⟨j,hj,hvv⟩ := (hr v).mp hv
    have common : ∃ z, m z r ∧ m x z ∧ m y z := by
      rcases compare h (omega_member_ordinal h hO i hi) (omega_member_ordinal h hO j hj) with he | hlt | hgt
      · exact ⟨v,hv,value_monotone h hO ha hi hj (Or.inr he) huv hvv x hxu,hyv⟩
      · exact ⟨v,hv,value_monotone h hO ha hi hj (Or.inl hlt) huv hvv x hxu,hyv⟩
      · exact ⟨u,hu,hxu,value_monotone h hO ha hj hi (Or.inl hgt) hvv huv y hyv⟩
    obtain ⟨z,hz,hxz,hyz⟩ := common
    obtain ⟨q,hq⟩ := h.power z
    have hpq : m p q := (hq p).mpr (fun w hw => by
      rcases (hp w).mp hw with rfl | rfl
      · exact hxz
      · exact hyz)
    exact (hb p).mpr ⟨q,hrpow z q hz hq,hpq⟩
  · intro x p hx hp
    obtain ⟨z,hz,hxz⟩ := (hb x).mp hx
    obtain ⟨q,hq⟩ := h.power z
    obtain ⟨w,hw⟩ := h.power q
    have hpq : ZFOrdinal.Subset m p q := by
      intro y hy
      apply (hq y).mpr
      intro t ht
      exact hrtr z hz x t hxz ((hp y).mp hy t ht)
    exact (hb p).mpr ⟨w,hrpow q w (hrpow z q hz hq) hw,(hw p).mpr hpq⟩

/-- If a transitive carrier is closed under powersets of its members, all
    internally finite powerset iterates of any member belong to the
    carrier. This uses a formula with the carrier as an ordinary parameter. -/
def staysCode (S : Step m) : ZFFormula := .all 4 (.imp (valueCode S) (.mem 4 5))

@[simp] theorem eval_staysCode (S : Step m) (v : Nat → W) :
    (staysCode S).eval m v ↔ ∀ x, Value S (v 2) (v 1) (v 0) x → m x (v 5) := by
  simp [staysCode,update]

theorem iterates_in_closed (h : ZFCAxioms m) {O a b : W} (hO : IsOmega m O)
    (hb : Closed m b) (ha : m a b) :
    ∀ n, m n O → ∀ x, Value (powersetStep h) (zero h) a n x → m x b := by
  let S := powersetStep h
  let v : Nat → W := fun i => if i = 2 then zero h else if i = 5 then b else a
  have hv (n : W) : (staysCode S).eval m (update v 0 n) ↔
      ∀ x, Value S (zero h) a n x → m x b := by simp [v,update]
  have hz : m (zero h) O := numeral_in_inductive h hO.1 0
  have hbase : (staysCode S).eval m (update v 0 (zero h)) := by
    apply (hv _).mpr
    intro x hx
    obtain ⟨y,_,hu⟩ := value_exists_unique h S hO a (zero h) hz
    have e := (hu x hx).trans (hu a (value_zero h S a)).symm
    exact e.symm ▸ ha
  have hs (n : W) (hn : m n O) (ih : (staysCode S).eval m (update v 0 n)) :
      (staysCode S).eval m (update v 0 (succ h n)) := by
    apply (hv _).mpr
    intro x hx
    obtain ⟨y,hy,_⟩ := value_exists_unique h S hO a n hn
    obtain ⟨z,hzrel⟩ := h.power y
    have hzval := value_next h S hO hn hy hzrel
    obtain ⟨w,_,hu⟩ := value_exists_unique h S hO a (succ h n) (succ_in_omega h hO hn)
    have e := (hu x hx).trans (hu z hzval).symm
    exact e.symm ▸ hb.2.2 y z ((hv n).mp ih y hy) hzrel
  intro n hn
  exact (hv n).mp (formula_induction h hO (staysCode S) v 0 hbase hs n hn)

/-- A concrete nonstandard powerset cut inside a closed carrier has all
    of its stages inside that carrier, even at nonstandard indices. -/
theorem stages_in_closed (h : ZFCAxioms m) {O a b : W} (hO : IsOmega m O)
    (hb : Closed m b) (ha : m a b) {n x : W} (hn : m n O)
    (hx : StageMember h a n x) : m x b := by
  obtain ⟨y,hy,hxy⟩ := hx
  exact hb.1 y x (iterates_in_closed h hO hb ha n hn y hy) hxy

end ZFPowerStages
end NFUTopos
