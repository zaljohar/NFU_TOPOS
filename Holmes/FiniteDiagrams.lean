import Holmes.FiniteSyntax
import Holmes.Ramsey

/-! Finite satisfiability of the actual atomic-indiscernibility demands.
    The finite configurations are assignments of integer names to source
    elements, not a new source set theory. -/
namespace Holmes.ModelTheory
universe u v

namespace HullTerm

theorem exists_prefix {Symbol : Nat → Type v} {U : Type u}
    (t : HullTerm Symbol Nat) (ops : ∀ {n}, Symbol n → (Fin n → U) → U) :
    ∃ n : Nat, ∀ g h : Nat → U, (∀ i, i < n → g i = h i) → t.eval ops g = t.eval ops h := by
  obtain ⟨l,hl⟩ := t.exists_finite_support ops
  have bound (l : List Nat) : ∃ n, ∀ i, i ∈ l → i < n := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons x xs ih =>
      obtain ⟨n,hn⟩ := ih
      refine ⟨max (x+1) n,?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · omega
      · have := hn i hi
        omega
  obtain ⟨n,hn⟩ := bound l
  exact ⟨n,fun g h agree => hl g h (fun i hi => agree i (hn i hi))⟩
end HullTerm

/-- Equality and membership of two terms, without an assertion of truth. -/
structure AtomicTest (Symbol : Nat → Type v) where
  left : HullTerm Symbol Nat
  right : HullTerm Symbol Nat
  equality : Bool

def AtomicTest.truth {Symbol : Nat → Type v} {U : Type u}
    (T : AtomicTest Symbol) (ops : ∀ {n}, Symbol n → (Fin n → U) → U)
    (R : U → U → Prop) (g : Nat → U) : Prop :=
  if T.equality then T.left.eval ops g = T.right.eval ops g
  else R (T.left.eval ops g) (T.right.eval ops g)

theorem AtomicTest.prefix {Symbol : Nat → Type v} {U : Type u}
    (T : AtomicTest Symbol) (ops : ∀ {n}, Symbol n → (Fin n → U) → U)
    (R : U → U → Prop) :
    ∃ n, ∀ g h : Nat → U, (∀ i, i < n → g i = h i) →
      (T.truth ops R g ↔ T.truth ops R h) := by
  obtain ⟨n,hn⟩ := T.left.exists_prefix ops
  obtain ⟨m,hm⟩ := T.right.exists_prefix ops
  refine ⟨max n m,?_⟩
  intro g h agree
  have l := hn g h (fun i hi => agree i (by omega))
  have r := hm g h (fun i hi => agree i (by omega))
  simp only [AtomicTest.truth,l,r]

inductive Demand (Symbol : Nat → Type v) where
  | order (i j : Int) (lt : i < j)
  | atoms (T : AtomicTest Symbol) (a b : Nat → Int)
      (incA : ∀ i j, i < j → a i < a j)
      (incB : ∀ i j, i < j → b i < b j)

def Demand.holds {Symbol : Nat → Type v} {U : Type u}
    (d : Demand Symbol) (ops : ∀ {n}, Symbol n → (Fin n → U) → U)
    (R : U → U → Prop) (g : Int → U) : Prop :=
  match d with
  | .order i j _ => R (g i) (g j)
  | .atoms T a b _ _ => T.truth ops R (fun i => g (a i)) ↔ T.truth ops R (fun i => g (b i))

def Demand.lower {Symbol : Nat → Type v} : Demand Symbol → Int
  | .order i j _ => min i j
  | .atoms _ a b _ _ => min (a 0) (b 0)

theorem finite_lower {Symbol : Nat → Type v} (ds : List (Demand Symbol)) :
    ∃ l : Int, ∀ d, d ∈ ds → l ≤ d.lower := by
  induction ds with
  | nil => exact ⟨0,by simp⟩
  | cons d ds ih =>
    obtain ⟨l,hl⟩ := ih
    refine ⟨min d.lower l,?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · omega
    · have := hl e he
      omega

noncomputable def prefixArity {Symbol : Nat → Type v} {U : Type u}
    (ops : ∀ {n}, Symbol n → (Fin n → U) → U) (R : U → U → Prop)
    (T : AtomicTest Symbol) : Nat := Classical.choose (T.prefix ops R)

noncomputable def ramseyTest {Symbol : Nat → Type v} {U : Type u}
    (ops : ∀ {n}, Symbol n → (Fin n → U) → U) (R : U → U → Prop)
    (seed : Nat → U) (T : AtomicTest Symbol) : Ramsey.Test := by
  classical
  exact ⟨prefixArity ops R T, fun tuple => decide (T.truth ops R
    (fun i => if hi : i < prefixArity ops R T then seed (tuple ⟨i,hi⟩) else seed 0))⟩

noncomputable def demandTest {Symbol : Nat → Type v} {U : Type u}
    (ops : ∀ {n}, Symbol n → (Fin n → U) → U) (R : U → U → Prop)
    (seed : Nat → U) : Demand Symbol → Ramsey.Test
  | .order _ _ _ => ⟨0,fun _ => true⟩
  | .atoms T _ _ _ _ => ramseyTest ops R seed T

/-- The seed elements may be the actual internal cumulative-hierarchy ranks.
    All of the model-theoretic demand types are independent of the definition
    of the desired rank predicate. -/
theorem finite_demands_satisfiable {Symbol : Nat → Type v} {U : Type u}
    (ops : ∀ {n}, Symbol n → (Fin n → U) → U)
    (R : U → U → Prop) (seed : Nat → U) (Good : U → Prop)
    (good : ∀ n, Good (seed n))
    (increasing : ∀ i j, i < j → R (seed i) (seed j))
    (ds : List (Demand Symbol)) :
    ∃ g : Int → U, (∀ i, Good (g i)) ∧ ∀ d, d ∈ ds → d.holds ops R g := by
  classical
  obtain ⟨l,hl⟩ := finite_lower ds
  obtain ⟨s,hs,hom⟩ := Ramsey.simultaneous_ramsey (ds.map (demandTest ops R seed))
  let g (i : Int) := seed (s (i-l).toNat)
  refine ⟨g,fun i => good _,?_⟩
  intro d hd
  have lower := hl d hd
  have mono := hom (demandTest ops R seed d) (List.mem_map.mpr ⟨d,hd,rfl⟩)
  cases d with
  | order i j hij =>
    change l ≤ min i j at lower
    exact increasing _ _ (hs _ _ (by omega))
  | atoms T a b ha hb =>
    change l ≤ min (a 0) (b 0) at lower
    let n := prefixArity ops R T
    let ta (i : Fin n) := (a i.val-l).toNat
    let tb (i : Fin n) := (b i.val-l).toNat
    have boundA (i : Nat) : l ≤ a i := by
      by_cases hi : i = 0
      · simpa [hi] using (show l ≤ a 0 by omega)
      · have := ha 0 i (by omega)
        omega
    have boundB (i : Nat) : l ≤ b i := by
      by_cases hi : i = 0
      · simpa [hi] using (show l ≤ b 0 by omega)
      · have := hb 0 i (by omega)
        omega
    have ia : Ramsey.TupleInc ta := by
      intro i j hij
      have := ha i.val j.val hij
      have := boundA i.val
      have := boundA j.val
      dsimp [ta]
      omega
    have ib : Ramsey.TupleInc tb := by
      intro i j hij
      have := hb i.val j.val hij
      have := boundB i.val
      have := boundB j.val
      dsimp [tb]
      omega
    change (ramseyTest ops R seed T).Good s at mono
    obtain ⟨c,hc⟩ := mono
    have eqColor := (hc ta ia).trans (hc tb ib).symm
    let fa (i : Nat) := if hi : i < n then seed (s (ta ⟨i,hi⟩)) else seed 0
    let fb (i : Nat) := if hi : i < n then seed (s (tb ⟨i,hi⟩)) else seed 0
    change decide (T.truth ops R fa) = decide (T.truth ops R fb) at eqColor
    have equ : T.truth ops R fa ↔ T.truth ops R fb := by
      constructor <;> intro h
      · have htrue : decide (T.truth ops R fa) = true := decide_eq_true h
        exact of_decide_eq_true (eqColor.symm.trans htrue)
      · have htrue : decide (T.truth ops R fb) = true := decide_eq_true h
        exact of_decide_eq_true (eqColor.trans htrue)
    have pr := Classical.choose_spec (T.prefix ops R)
    have aa : T.truth ops R (fun i => g (a i)) ↔ T.truth ops R fa :=
      pr _ _ (by intro i hi; simp [fa,g,ta,hi,n,prefixArity])
    have bb : T.truth ops R (fun i => g (b i)) ↔ T.truth ops R fb :=
      pr _ _ (by intro i hi; simp [fb,g,tb,hi,n,prefixArity])
    exact aa.trans (equ.trans bb.symm)

end Holmes.ModelTheory
