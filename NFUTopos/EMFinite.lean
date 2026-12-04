import NFUTopos.EMCompactness
import NFUTopos.Ramsey

namespace NFUTopos
universe u

namespace EMTerm
/-- A finite symmetric interval containing every indiscernible index of a term. -/
def radius : EMTerm → Nat
  | .fixed _ => 0
  | .ind i => max i.toNat (-i).toNat
  | .app _ _ n args => Finset.univ.sup (fun a : Fin n => radius (args a))

theorem eval_agree_inds {W : Type u} (s : EMTerm) (c : Nat → W)
    (d e : Int → W) (op : (p : ZFFormula) → (i n : Nat) → (Fin n → W) → W)
    (B : Nat) (hB : s.radius ≤ B)
    (h : ∀ i : Int, -(B : Int) ≤ i → i ≤ (B : Int) → d i = e i) :
    s.eval c d op = s.eval c e op := by
  induction s with
  | fixed i => rfl
  | ind i =>
    change d i = e i
    simp only [radius, max_le_iff] at hB
    exact h i (by omega) (by omega)
  | app p i n args ih =>
    change op p i n (fun a => (args a).eval c d op) =
      op p i n (fun a => (args a).eval c e op)
    congr 1
    funext a
    apply ih a
    exact le_trans (Finset.le_sup (f := fun a : Fin n => (args a).radius)
      (Finset.mem_univ a)) hB

theorem eval_shift {W : Type u} (s : EMTerm) (c : Nat → W)
    (d : Int → W) (op : (p : ZFFormula) → (i n : Nat) → (Fin n → W) → W) (k : Int) :
    (s.shift k).eval c d op = s.eval c (fun i => d (i+k)) op := by
  induction s with
  | fixed i => rfl
  | ind i => rfl
  | app p i n args ih =>
    change op p i n (fun a => ((args a).shift k).eval c d op) =
      op p i n (fun a => (args a).eval c (fun i => d (i+k)) op)
    exact congrArg (op p i n) (funext ih)
end EMTerm

namespace Ramsey
/-- Explicit finite windows; avoids depending on a sorting API. -/
def window (f : Nat → Nat) (a : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => f a :: window f (a+1) n

def lookup : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n+1 => lookup xs n

@[simp] theorem window_length (f : Nat → Nat) (a n : Nat) :
    (window f a n).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [window, ih]

theorem lookup_window (f : Nat → Nat) (a n k : Nat) (hk : k < n) :
    lookup (window f a n) k = f (a+k) := by
  induction n generalizing a k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp [window,lookup]
    | succ k =>
      change lookup (window f (a+1) n) k = f (a+(k+1))
      rw [ih (a+1) k (by omega)]
      congr 1 <;> omega

theorem window_mem (f : Nat → Nat) (a n x : Nat) (h : x ∈ window f a n) :
    ∃ k, k < n ∧ x = f (a+k) := by
  induction n generalizing a with
  | zero => simp [window] at h
  | succ n ih =>
    simp only [window, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨0, by omega, by simpa using h⟩
    · obtain ⟨k,hk,he⟩ := ih (a+1) h
      exact ⟨k+1,by omega,by simpa [Nat.add_assoc,Nat.add_comm 1 k] using he⟩

theorem window_inc (f : Nat → Nat) (hf : ∀ a b, a < b → f a < f b)
    (a n : Nat) : Increasing (window f a n) := by
  induction n generalizing a with
  | zero => trivial
  | succ n ih =>
    refine ⟨?_,ih (a+1)⟩
    intro y hy
    obtain ⟨k,_,rfl⟩ := window_mem f (a+1) n y hy
    exact hf _ _ (by omega)

/-- Enumerate an unbounded subset by an externally increasing sequence. -/
theorem exists_sequence {S : Nat → Prop} (h : Unbounded S) :
    ∃ f : Nat → Nat, (∀ i, S (f i)) ∧ ∀ i j, i < j → f i < f j := by
  classical
  let next (k : Nat) := Classical.choose (h k)
  have hn (k : Nat) : k < next k ∧ S (next k) := Classical.choose_spec (h k)
  let f : Nat → Nat := Nat.rec (next 0) (fun _ x => next x)
  have step (i : Nat) : f i < f (i+1) := (hn (f i)).1
  refine ⟨f,?_,?_⟩
  · intro i
    cases i with
    | zero => exact (hn 0).2
    | succ i => exact (hn (f i)).2
  · intro i j hij
    induction j generalizing i with
    | zero => omega
    | succ j ih =>
      by_cases he : i = j
      · subst i; exact step j
      · exact Nat.lt_trans (ih i (by omega)) (step j)
end Ramsey

/-- A finite list of atomic shift tests, before any choice of constants. -/
structure AtomicShift where
  k : Int
  s : EMTerm
  t : EMTerm

namespace AtomicShift

def radius (q : AtomicShift) : Nat :=
  max (max q.k.toNat (-q.k).toNat) (max q.s.radius q.t.radius)

def test (q : AtomicShift) : EMConstraint := EMConstraint.shiftTest q.k q.s q.t

def testsRadius : List AtomicShift → Nat
  | [] => 0
  | q :: qs => max q.radius (testsRadius qs)

theorem radius_le_of_mem (q : AtomicShift) (qs : List AtomicShift) (h : q ∈ qs) :
    q.radius ≤ testsRadius qs := by
  induction qs with
  | nil => simp at h
  | cons a as ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

/-- Color a window by one atomic comparison of the same two terms. -/
noncomputable def color {W : Type u} (M : EMData W) (seed : Nat → W)
    (B : Nat) (q : AtomicShift) (membership : Bool) (xs : List Nat) : Bool := by
  classical
  let d (i : Int) := seed (Ramsey.lookup xs (i + (B : Int)).toNat)
  let a := q.s.eval M.fixed d M.op
  let b := q.t.eval M.fixed d M.op
  exact if membership then decide (M.mem a b) else decide (a = b)

noncomputable def colors {W : Type u} (M : EMData W) (seed : Nat → W) (B : Nat)
    (qs : List AtomicShift) : List (Nat × (List Nat → Bool)) :=
  qs.flatMap (fun q => [(2*B+1,color M seed B q false), (2*B+1,color M seed B q true)])

/-- The same Skolem functions remain witness functions when we only change
    indiscernible constants. -/
def reassign {W : Type u} (M : EMData W) (d : Int → W) : EMData W :=
  { M with inds := d }

/-- Finite realization of every atomic shift test. The original membership
    relation, fixed constants and Skolem functions are unchanged. The relevant
    assigned indiscernibles come from a finite portion of an increasing seed.
    Additional order requirements can therefore be handled on the same seed. -/
theorem realize {W : Type u} (M : EMData W) (seed : Nat → W) (qs : List AtomicShift) :
    ∃ f : Nat → Nat, (∀ i j, i < j → f i < f j) ∧
      let B := testsRadius qs
      let N := reassign M (fun i => seed (f (i + (2*(B : Int))).toNat))
      ∀ q ∈ qs, q.test.Holds N := by
  classical
  let B := testsRadius qs
  let cs := colors M seed B qs
  have hun : Ramsey.Unbounded (fun _ => True) := fun k => ⟨k+1,by omega,trivial⟩
  obtain ⟨T,hT,_,hcs⟩ := Ramsey.simultaneous cs (fun _ => True) hun
  obtain ⟨f,hf,hinc⟩ := Ramsey.exists_sequence hT
  refine ⟨f,hinc,?_⟩
  dsimp only
  intro q hq
  have hb := radius_le_of_mem q qs hq
  have hsb : q.s.radius ≤ B := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hb
  have htb : q.t.radius ≤ B := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hb
  have hkb : max q.k.toNat (-q.k).toNat ≤ B := le_trans (le_max_left _ _) hb
  have hk1 : -(B : Int) ≤ q.k := by omega
  have hk2 : q.k ≤ (B : Int) := by omega
  let d (i : Int) := seed (f (i + (2*(B : Int))).toNat)
  let l := Ramsey.window f B (2*B+1)
  let r := Ramsey.window f ((B : Int)+q.k).toNat (2*B+1)
  let dl (i : Int) := seed (Ramsey.lookup l (i+(B : Int)).toNat)
  let dr (i : Int) := seed (Ramsey.lookup r (i+(B : Int)).toNat)
  have hleft (i : Int) (hi : -(B : Int) ≤ i) (hi' : i ≤ (B : Int)) : d i = dl i := by
    dsimp [d,dl,l]
    rw [Ramsey.lookup_window _ _ _ _ (by omega)]
    congr 2 <;> omega
  have hright (i : Int) (hi : -(B : Int) ≤ i) (hi' : i ≤ (B : Int)) : d (i+q.k) = dr i := by
    dsimp [d,dr,r]
    rw [Ramsey.lookup_window _ _ _ _ (by omega)]
    congr 2 <;> omega
  have hsl := q.s.eval_agree_inds M.fixed d dl M.op B hsb hleft
  have htl := q.t.eval_agree_inds M.fixed d dl M.op B htb hleft
  have hsr := q.s.eval_agree_inds M.fixed (fun i => d (i+q.k)) dr M.op B hsb hright
  have htr := q.t.eval_agree_inds M.fixed (fun i => d (i+q.k)) dr M.op B htb hright
  have same (m : Bool) : color M seed B q m l = color M seed B q m r := by
    have hm : (2*B+1,color M seed B q m) ∈ cs := by
      dsimp [cs,colors]
      apply List.mem_flatMap.mpr
      refine ⟨q,hq,?_⟩
      cases m <;> simp
    obtain ⟨b,hb⟩ := hcs _ hm
    have hl : ∀ x ∈ l, T x := by
      intro x hx
      obtain ⟨k,_,rfl⟩ := Ramsey.window_mem f B (2*B+1) x hx
      exact hf _
    have hr : ∀ x ∈ r, T x := by
      intro x hx
      obtain ⟨k,_,rfl⟩ := Ramsey.window_mem f ((B : Int)+q.k).toNat (2*B+1) x hx
      exact hf _
    exact (hb l (Ramsey.window_length _ _ _) (Ramsey.window_inc f hinc _ _) hl).trans
      (hb r (Ramsey.window_length _ _ _) (Ramsey.window_inc f hinc _ _) hr).symm
  apply (EMConstraint.holds_shiftTest (reassign M d) q.k q.s q.t).mpr
  change (q.s.eval M.fixed d M.op = q.t.eval M.fixed d M.op ↔
      (q.s.shift q.k).eval M.fixed d M.op = (q.t.shift q.k).eval M.fixed d M.op) ∧
    (M.mem (q.s.eval M.fixed d M.op) (q.t.eval M.fixed d M.op) ↔
      M.mem ((q.s.shift q.k).eval M.fixed d M.op) ((q.t.shift q.k).eval M.fixed d M.op))
  rw [q.s.eval_shift, q.t.eval_shift,hsl,htl,hsr,htr]
  constructor
  · have hh := same false
    change decide (q.s.eval M.fixed dl M.op = q.t.eval M.fixed dl M.op) =
      decide (q.s.eval M.fixed dr M.op = q.t.eval M.fixed dr M.op) at hh
    constructor <;> intro h <;> by_contra hn <;> simp_all
  · have hh := same true
    change decide (M.mem (q.s.eval M.fixed dl M.op) (q.t.eval M.fixed dl M.op)) =
      decide (M.mem (q.s.eval M.fixed dr M.op) (q.t.eval M.fixed dr M.op)) at hh
    constructor <;> intro h <;> by_contra hn <;> simp_all
end AtomicShift
end NFUTopos

namespace NFUTopos
universe u

/-- Requirements for the combined Ehrenfeucht--Mostowski construction.
    The source model must supply arbitrarily good fixed parameters and an
    increasing seed for the requested unary and binary first-order tests. -/
inductive EMRequirement (C A B : Type) where
  | shift : AtomicShift → EMRequirement C A B
  | fixed : C → EMRequirement C A B
  | unary : A → Int → EMRequirement C A B
  | binary : B → (i j : Int) → i < j → EMRequirement C A B

namespace EMRequirement
variable {C A B : Type}

def fixedTest (p : ZFFormula) : EMConstraint := ⟨p, EMTerm.fixed⟩
def unaryTest (p : ZFFormula) (i : Int) : EMConstraint :=
  ⟨p,fun k => if k = 0 then .ind i else .fixed k⟩
def binaryTest (p : ZFFormula) (i j : Int) : EMConstraint :=
  ⟨p,fun k => if k = 0 then .ind i else if k = 1 then .ind j else .fixed k⟩

def test (pc : C → ZFFormula) (pa : A → ZFFormula) (pb : B → ZFFormula) :
    EMRequirement C A B → EMConstraint
  | .shift q => q.test
  | .fixed c => fixedTest (pc c)
  | .unary a i => unaryTest (pa a) i
  | .binary b i j _ => binaryTest (pb b) i j

/-- Dummy shift tests contribute indices to the radius without imposing any
    extra condition (their shift is zero). This permits a single global
    assignment for the finite list, including order requirements. -/
def radiusTests : EMRequirement C A B → List AtomicShift
  | .shift q => [q]
  | .fixed _ => []
  | .unary _ i => [⟨0,.ind i,.ind i⟩]
  | .binary _ i j _ => [⟨0,.ind i,.ind j⟩]

def radiusList (rs : List (EMRequirement C A B)) : List AtomicShift :=
  rs.flatMap radiusTests

theorem radius_member (rs : List (EMRequirement C A B)) (r : EMRequirement C A B)
    (hr : r ∈ rs) (q : AtomicShift) (hq : q ∈ r.radiusTests) : q ∈ radiusList rs := by
  exact List.mem_flatMap.mpr ⟨r,hr,hq⟩

theorem index_bounds {i j : Int} {R : Nat}
    (h : (AtomicShift.mk 0 (.ind i) (.ind j)).radius ≤ R) :
    (-(R : Int) ≤ i ∧ i ≤ (R : Int)) ∧ (-(R : Int) ≤ j ∧ j ≤ (R : Int)) := by
  simp only [AtomicShift.radius,EMTerm.radius,max_le_iff] at h
  rcases h with ⟨_,⟨⟨hi,hi'⟩,⟨hj,hj'⟩⟩⟩
  exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩

/-- Finite realization with simultaneous fixed, unary and ordered binary
    tests. The explicit input consists of tests satisfied on the seed, not
    shift invariance. In particular the latter is obtained by Ramsey. -/
theorem combined_finite {W : Type u} (M : EMData W) (seed : Nat → W)
    (pc : C → ZFFormula) (pa : A → ZFFormula) (pb : B → ZFFormula)
    (rs : List (EMRequirement C A B))
    (hc : ∀ c, EMRequirement.fixed c ∈ rs → (pc c).eval M.mem M.fixed)
    (ha : ∀ a i, EMRequirement.unary a i ∈ rs → ∀ n,
      (pa a).eval M.mem (fun k => if k = 0 then seed n else M.fixed k))
    (hb : ∀ b i j (h : i < j), EMRequirement.binary b i j h ∈ rs → ∀ n l, n < l →
      (pb b).eval M.mem (fun k => if k = 0 then seed n else if k = 1 then seed l else M.fixed k)) :
    ∃ N : EMData W, N.mem = M.mem ∧ N.fixed = M.fixed ∧
      ∀ r ∈ rs, (test pc pa pb r).Holds N := by
  classical
  let qs := radiusList rs
  let R := AtomicShift.testsRadius qs
  obtain ⟨f,hinc,hf⟩ := AtomicShift.realize M seed qs
  let d (i : Int) := seed (f (i + (2*(R : Int))).toNat)
  let N := AtomicShift.reassign M d
  refine ⟨N,rfl,rfl,?_⟩
  intro r hr
  cases r with
  | shift q =>
    exact hf q (radius_member rs (.shift q) hr q (by simp [radiusTests]))
  | fixed c =>
    exact hc c hr
  | unary a i =>
    have h := ha a i hr (f (i+(2*(R : Int))).toNat)
    change (pa a).eval M.mem (fun k => if k = 0 then d i else M.fixed k) at h
    have he : (fun k => N.value ((unaryTest (pa a) i).args k)) =
        (fun k => if k = 0 then d i else M.fixed k) := by
      funext k
      by_cases hk : k = 0 <;> simp [unaryTest,hk,N,AtomicShift.reassign,EMData.value,EMTerm.eval]
    change (pa a).eval M.mem (fun k => N.value ((unaryTest (pa a) i).args k))
    rw [he]
    exact h
  | binary b i j hij =>
    have hm := radius_member rs (.binary b i j hij) hr ⟨0,.ind i,.ind j⟩ (by simp [radiusTests])
    have hs := AtomicShift.radius_le_of_mem ⟨0,.ind i,.ind j⟩ qs hm
    have hbd := index_bounds hs
    have hlt : (i+(2*(R : Int))).toNat < (j+(2*(R : Int))).toNat := by
      rcases hbd with ⟨⟨hi,hi'⟩,⟨hj,hj'⟩⟩
      omega
    have hh := hb b i j hij hr _ _ (hinc _ _ hlt)
    have he : (fun k => N.value ((binaryTest (pb b) i j).args k)) =
        (fun k => if k = 0 then d i else if k = 1 then d j else M.fixed k) := by
      funext k
      by_cases hk : k = 0
      · simp [binaryTest,hk,N,AtomicShift.reassign,EMData.value,EMTerm.eval]
      · by_cases hk' : k = 1 <;> simp [binaryTest,hk,hk',N,AtomicShift.reassign,EMData.value,EMTerm.eval]
    change (pb b).eval M.mem (fun k => N.value ((binaryTest (pb b) i j).args k))
    rw [he]
    exact hh

/-- The generic EM model-existence bridge. Fixed/unary/binary formulas are
    arbitrary pure first-order formulas. The only remaining source-side
    obligation is a seed satisfying each finite set of non-shift tests.
    No indiscernibility or automorphism is assumed of that seed. -/
theorem combined_compactness {W : Type} (m : W → W → Prop) (hz : ZFCAxioms m) (z : W)
    (pc : C → ZFFormula) (pa : A → ZFFormula) (pb : B → ZFFormula)
    (seed_exists : ∀ rs : List (EMRequirement C A B), ∃ (fixed : Nat → W) (seed : Nat → W),
      (∀ c, EMRequirement.fixed c ∈ rs → (pc c).eval m fixed) ∧
      (∀ a i, EMRequirement.unary a i ∈ rs → ∀ n,
        (pa a).eval m (fun k => if k = 0 then seed n else fixed k)) ∧
      (∀ b i j (h : i < j), EMRequirement.binary b i j h ∈ rs → ∀ n l, n < l →
        (pb b).eval m (fun k => if k = 0 then seed n else if k = 1 then seed l else fixed k))) :
    ∃ V : Type, ∃ M : EMData V, ZFCAxioms M.mem ∧ M.ShiftInvariant ∧
      (∀ c, (fixedTest (pc c)).Holds M) ∧
      (∀ a i, (unaryTest (pa a) i).Holds M) ∧
      (∀ b i j, i < j → (binaryTest (pb b) i j).Holds M) := by
  classical
  have hfinite (s : Finset (EMRequirement C A B)) : ∃ M : EMData W,
      ZFCAxioms M.mem ∧ ∀ r ∈ s, (test pc pa pb r).Holds M := by
    let rs := s.toList
    obtain ⟨fixed,seed,hc,ha,hb⟩ := seed_exists rs
    let M : EMData W := {
      mem := m
      fixed := fixed
      inds := fun _ => z
      op := chooseSkolem m (fixed 0)
      witness := chooseSkolem_spec m (fixed 0) }
    obtain ⟨N,hN,_,h⟩ := combined_finite M seed pc pa pb rs hc ha hb
    refine ⟨N,?_,?_⟩
    · rw [hN]; exact hz
    · intro r hr
      exact h r (by simpa [rs] using hr)
  obtain ⟨V,M,hM,hall⟩ := em_compactness (EMRequirement C A B) (test pc pa pb) z hfinite
  refine ⟨V,M,hM,?_,?_,?_,?_⟩
  · intro k s t
    exact (EMConstraint.holds_shiftTest M k s t).mp (hall (.shift ⟨k,s,t⟩))
  · intro c; exact hall (.fixed c)
  · intro a i; exact hall (.unary a i)
  · intro b i j h; exact hall (.binary b i j h)
end EMRequirement
end NFUTopos
