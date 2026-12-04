import NFUTopos.ZFLogic
namespace NFUTopos
universe u

/-- A Skolem symbol has a finite arity, a pure membership formula, and the
    index of its witness variable. Fixed constants include the nonstandard
    natural-number marker and a default element. Integer constants are the
    order indiscernibles. -/
inductive EMTerm where
  | fixed : Nat → EMTerm
  | ind : Int → EMTerm
  | app : (p : ZFFormula) → (i n : Nat) → (Fin n → EMTerm) → EMTerm

namespace EMTerm

def eval {W : Type u} (c : Nat → W) (d : Int → W)
    (op : (p : ZFFormula) → (i n : Nat) → (Fin n → W) → W) : EMTerm → W
  | .fixed i => c i
  | .ind i => d i
  | .app p i n args => op p i n (fun k => eval c d op (args k))

def shift (k : Int) : EMTerm → EMTerm
  | .fixed i => .fixed i
  | .ind i => .ind (i+k)
  | .app p i n args => .app p i n (fun a => shift k (args a))

theorem shift_zero (s : EMTerm) : s.shift 0 = s := by
  induction s with
  | fixed i => rfl
  | ind i => simp [shift]
  | app p i n args ih =>
    have hh : (fun a => (args a).shift 0) = args := funext ih
    simp only [shift, hh]

theorem shift_add (s : EMTerm) (k l : Int) : (s.shift k).shift l = s.shift (k+l) := by
  induction s with
  | fixed i => rfl
  | ind i => simp [shift, Int.add_assoc]
  | app p i n args ih =>
    have hh : (fun a => ((args a).shift k).shift l) = (fun a => (args a).shift (k+l)) := funext ih
    simp only [shift, hh]
end EMTerm

/-- Valuation obtained from a finite tuple, with a default outside its length. -/
def tupleVal {W : Type u} (z : W) {n : Nat} (a : Fin n → W) (i : Nat) : W :=
  if h : i < n then a ⟨i,h⟩ else z

/-- Skolem functions exist in any nonempty model by metatheoretic choice.
    They do not require definable global choice in the source model. -/
noncomputable def chooseSkolem {W : Type u} (m : W → W → Prop) (z : W)
    (p : ZFFormula) (i n : Nat) (a : Fin n → W) : W := by
  classical
  exact if h : ∃ w, p.eval m (update (tupleVal z a) i w)
    then Classical.choose h else z

theorem chooseSkolem_spec {W : Type u} (m : W → W → Prop) (z : W)
    (p : ZFFormula) (i n : Nat) (a : Fin n → W)
    (h : ∃ w, p.eval m (update (tupleVal z a) i w)) :
    p.eval m (update (tupleVal z a) i (chooseSkolem m z p i n a)) := by
  classical
  simpa only [chooseSkolem, dif_pos h] using Classical.choose_spec h

/-- Concrete term hull of the given Skolemized structure. -/
structure EMData (W : Type u) where
  mem : W → W → Prop
  fixed : Nat → W
  inds : Int → W
  op : (p : ZFFormula) → (i n : Nat) → (Fin n → W) → W
  witness : ∀ (p : ZFFormula) (i n : Nat) (a : Fin n → W), (∃ w, p.eval mem (update (tupleVal (fixed 0) a) i w)) →
    p.eval mem (update (tupleVal (fixed 0) a) i (op p i n a))

namespace EMData
variable {W : Type u} (M : EMData W)

def value (s : EMTerm) : W := s.eval M.fixed M.inds M.op
def Hull : Type u := {x : W // ∃ s : EMTerm, M.value s = x}
def termIn (s : EMTerm) : M.Hull := ⟨M.value s, s,rfl⟩
def hmem (x y : M.Hull) : Prop := M.mem x.val y.val

noncomputable def repr (x : M.Hull) : EMTerm := Classical.choose x.property
theorem repr_value (x : M.Hull) : M.value (M.repr x) = x.val := Classical.choose_spec x.property

theorem mk_repr (x : M.Hull) : M.termIn (M.repr x) = x := Subtype.ext (M.repr_value x)

def fixedIn (i : Nat) : M.Hull := M.termIn (.fixed i)
def indIn (i : Int) : M.Hull := M.termIn (.ind i)
instance : Nonempty M.Hull := ⟨M.fixedIn 0⟩

/-- Every pure first-order existential statement with hull parameters has
    a witness in the hull if it has one in the ambient model. -/
theorem witness_in_hull (p : ZFFormula) (i : Nat) (v : Nat → M.Hull)
    (h : ∃ w : W, p.eval M.mem (update (fun k => (v k).val) i w)) :
    ∃ w : M.Hull, p.eval M.mem (update (fun k => (v k).val) i w.val) := by
  classical
  let n := p.bound
  let ts : Fin n → EMTerm := fun k => M.repr (v k.val)
  let a : Fin n → W := fun k => M.value (ts k)
  have agree (w : W) : p.eval M.mem (update (tupleVal (M.fixed 0) a) i w) ↔
      p.eval M.mem (update (fun k => (v k).val) i w) := by
    apply p.eval_agree
    intro k hk
    by_cases e : k = i
    · simp [update,e]
    · simp only [update,e,if_false]
      have hk' : k < n := hk
      simp only [tupleVal,dif_pos hk',a,ts]
      exact M.repr_value (v k)
  obtain ⟨w,hw⟩ := h
  have hs := M.witness p i n a ⟨w,(agree w).mpr hw⟩
  let q := M.termIn (.app p i n ts)
  exact ⟨q,(agree q.val).mp hs⟩

theorem val_update (v : Nat → M.Hull) (i : Nat) (x : M.Hull) :
    (fun k => (update v i x k).val) = update (fun k => (v k).val) i x.val := by
  funext k
  by_cases h : k = i <;> simp [update,h]

/-- Tarski--Vaught proof by formula induction for the entire pure syntax. -/
theorem elementary (p : ZFFormula) (v : Nat → M.Hull) :
    p.eval M.hmem v ↔ p.eval M.mem (fun k => (v k).val) := by
  classical
  induction p generalizing v with
  | eq i j =>
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  | mem i j => exact Iff.rfl
  | bot => exact Iff.rfl
  | imp p q ip iq =>
    change (p.eval M.hmem v → q.eval M.hmem v) ↔ _
    exact ⟨fun h x => (iq v).mp (h ((ip v).mpr x)),
      fun h x => (iq v).mpr (h ((ip v).mp x))⟩
  | all i p ih =>
    change (∀ x : M.Hull, p.eval M.hmem (update v i x)) ↔
      ∀ x : W, p.eval M.mem (update (fun k => (v k).val) i x)
    constructor
    · intro h x
      apply Classical.byContradiction
      intro hn
      have hex : ∃ w : W, p.neg.eval M.mem (update (fun k => (v k).val) i w) := ⟨x,hn⟩
      obtain ⟨w,hw⟩ := M.witness_in_hull p.neg i v hex
      have hgood := (ih (update v i w)).mp (h w)
      rw [M.val_update] at hgood
      exact hw hgood
    · intro h x
      apply (ih (update v i x)).mpr
      rw [M.val_update]
      exact h x.val

/-- This is the atomic term consequence of order indiscernibility. It is
    explicitly an input, not an assumption on the final consistency theorem.
    The compactness/Ramsey construction must produce this property. -/
def ShiftInvariant : Prop :=
  ∀ k : Int, ∀ s t : EMTerm,
    (M.value s = M.value t ↔ M.value (s.shift k) = M.value (t.shift k)) ∧
    (M.mem (M.value s) (M.value t) ↔ M.mem (M.value (s.shift k)) (M.value (t.shift k)))

noncomputable def shiftMap (k : Int) (x : M.Hull) : M.Hull := M.termIn ((M.repr x).shift k)

theorem shiftMap_term (h : M.ShiftInvariant) (k : Int) (s : EMTerm) :
    M.shiftMap k (M.termIn s) = M.termIn (s.shift k) := by
  apply Subtype.ext
  exact (h k (M.repr (M.termIn s)) s).1.mp (M.repr_value (M.termIn s))

theorem shiftMap_zero (h : M.ShiftInvariant) (x : M.Hull) : M.shiftMap 0 x = x := by
  apply Subtype.ext
  change M.value ((M.repr x).shift 0) = x.val
  rw [EMTerm.shift_zero, M.repr_value]

theorem shiftMap_comp (h : M.ShiftInvariant) (k l : Int) (x : M.Hull) :
    M.shiftMap l (M.shiftMap k x) = M.shiftMap (k+l) x := by
  calc
    M.shiftMap l (M.shiftMap k x) = M.shiftMap l (M.shiftMap k (M.termIn (M.repr x))) := by rw [M.mk_repr]
    _ = M.shiftMap l (M.termIn ((M.repr x).shift k)) := by rw [M.shiftMap_term h]
    _ = M.termIn (((M.repr x).shift k).shift l) := M.shiftMap_term h l _
    _ = M.termIn ((M.repr x).shift (k+l)) := by rw [EMTerm.shift_add]
    _ = M.shiftMap (k+l) (M.termIn (M.repr x)) := (M.shiftMap_term h _ _).symm
    _ = M.shiftMap (k+l) x := by rw [M.mk_repr]

theorem shiftMap_mem (h : M.ShiftInvariant) (k : Int) (x y : M.Hull) :
    M.hmem (M.shiftMap k x) (M.shiftMap k y) ↔ M.hmem x y := by
  change M.mem (M.value ((M.repr x).shift k)) (M.value ((M.repr y).shift k)) ↔ M.mem x.val y.val
  have hh := (h k (M.repr x) (M.repr y)).2.symm
  rw [M.repr_value x, M.repr_value y] at hh
  exact hh

theorem shiftMap_fixed (h : M.ShiftInvariant) (k : Int) (i : Nat) :
    M.shiftMap k (M.fixedIn i) = M.fixedIn i := M.shiftMap_term h k (.fixed i)

theorem shiftMap_ind (h : M.ShiftInvariant) (k i : Int) :
    M.shiftMap k (M.indIn i) = M.indIn (i+k) := M.shiftMap_term h k (.ind i)

/-- Explicit membership automorphism, with a two-sided inverse. -/
structure MemAutomorphism (U : Type u) (m : U → U → Prop) where
  toFun : U → U
  invFun : U → U
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x
  mem_iff : ∀ x y, m (toFun x) (toFun y) ↔ m x y

noncomputable def automorphism (h : M.ShiftInvariant) (k : Int) : MemAutomorphism M.Hull M.hmem where
  toFun := M.shiftMap k
  invFun := M.shiftMap (-k)
  left_inv := by
    intro x
    rw [M.shiftMap_comp h]
    have hk : k + -k = 0 := by omega
    rw [hk]
    exact M.shiftMap_zero h x
  right_inv := by
    intro x
    rw [M.shiftMap_comp h]
    have hk : -k + k = 0 := by omega
    rw [hk]
    exact M.shiftMap_zero h x
  mem_iff := M.shiftMap_mem h k

end EMData
end NFUTopos
