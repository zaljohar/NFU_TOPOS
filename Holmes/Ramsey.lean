import Holmes.ClassicalTactics
import Lean

/-! Infinite Ramsey for two colors and arbitrary finite arity. Iteration of
    this result gives homogeneity for a finite list of atomic tests. No
    set-theoretic model assumptions occur in this combinatorial proof. -/
namespace Holmes.ModelTheory.Ramsey

def Inc (s : Nat → Nat) : Prop := ∀ i j, i < j → s i < s j
def TupleInc {n : Nat} (s : Fin n → Nat) : Prop :=
  ∀ i j, i.val < j.val → s i < s j

theorem Inc.monotone {s : Nat → Nat} (h : Inc s) {i j : Nat} (hij : i ≤ j) : s i ≤ s j := by
  rcases Nat.lt_or_eq_of_le hij with hlt | heq
  · exact Nat.le_of_lt (h i j hlt)
  · subst j; exact Nat.le_refl _

theorem Inc.reflect_lt {s : Nat → Nat} (h : Inc s) {i j : Nat} (hij : s i < s j) : i < j := by
  by_contra hnot
  exact (Nat.not_lt_of_ge (h.monotone (by omega))) hij

theorem Inc.comp {s t : Nat → Nat} (hs : Inc s) (ht : Inc t) : Inc (fun i => s (t i)) :=
  fun i j hij => hs _ _ (ht _ _ hij)

def Homogeneous {n : Nat} (color : (Fin n → Nat) → Bool)
    (s : Nat → Nat) (b : Bool) : Prop :=
  ∀ t : Fin n → Nat, TupleInc t → color (fun i => s (t i)) = b

theorem Homogeneous.thin {n : Nat} {color : (Fin n → Nat) → Bool}
    {s k : Nat → Nat} {b : Bool} (h : Homogeneous color s b) (hk : Inc k) :
    Homogeneous color (fun i => s (k i)) b := by
  intro t ht
  exact h (fun i => k (t i)) (fun i j hij => hk _ _ (ht i j hij))

theorem inc_of_succ (s : Nat → Nat) (h : ∀ n, s n < s (n+1)) : Inc s := by
  intro i j hij
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : i = j
    · simpa [e] using h j
    · exact Nat.lt_trans (ih (by omega)) (h j)

/-- Infinite pigeonhole for two colors, proved by choosing successive indices
    in an unbounded color class, or taking a tail of the other color. -/
theorem infinite_pigeonhole (color : Nat → Bool) :
    ∃ s : Nat → Nat, Inc s ∧ ∃ b, ∀ n, color (s n) = b := by
  classical
  by_cases h : ∀ n, ∃ k, n ≤ k ∧ color k = false
  · let pick (n : Nat) := Classical.choose (h n)
    have hp (n : Nat) : n ≤ pick n ∧ color (pick n) = false := Classical.choose_spec (h n)
    let s : Nat → Nat := Nat.rec (pick 0) (fun _ k => pick (k+1))
    have hi (n : Nat) : s n < s (n+1) := by
      change s n < pick (s n+1)
      have := (hp (s n+1)).1
      omega
    refine ⟨s,inc_of_succ s hi,false,?_⟩
    intro n
    cases n with
    | zero => exact (hp 0).2
    | succ n => exact (hp (s n+1)).2
  · have hn : ∃ n, ¬ ∃ k, n ≤ k ∧ color k = false := by
      by_contra hh
      apply h
      intro n
      by_contra hk
      exact hh ⟨n,hk⟩
    obtain ⟨n,hn⟩ := hn
    refine ⟨fun k => n+k, by intro i j hij; exact Nat.add_lt_add_left hij n,true,?_⟩
    intro k
    cases he : color (n+k) with
    | false => exact (hn ⟨n+k,by omega,he⟩).elim
    | true => rfl

/-- Induction on arity. At each stage keep the first point and thin its tail
    by the induction hypothesis. Future chosen points are in that thinned
    tail. A final pigeonhole step makes the color independent of first point. -/
theorem infinite_ramsey (n : Nat) (color : (Fin n → Nat) → Bool) :
    ∃ s : Nat → Nat, Inc s ∧ ∃ b, Homogeneous color s b := by
  classical
  induction n with
  | zero =>
    refine ⟨id,fun _ _ h => h,color Fin.elim0,?_⟩
    intro t ht
    apply congrArg color
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    let Reservoir := {s : Nat → Nat // Inc s}
    let tailColor (r : Reservoir) (t : Fin n → Nat) : Bool :=
      color (Fin.cases (r.val 0) (fun i => r.val (t i + 1)))
    let thinning (r : Reservoir) : Nat → Nat := Classical.choose (ih (tailColor r))
    have thinInc (r : Reservoir) : Inc (thinning r) :=
      (Classical.choose_spec (ih (tailColor r))).1
    let shade (r : Reservoir) : Bool := Classical.choose (Classical.choose_spec (ih (tailColor r))).2
    have shadeSpec (r : Reservoir) : Homogeneous (tailColor r) (thinning r) (shade r) :=
      Classical.choose_spec (Classical.choose_spec (ih (tailColor r))).2
    let next (r : Reservoir) : Reservoir :=
      ⟨fun k => r.val (thinning r k+1),fun i j hij => r.property _ _ (by
        have := thinInc r i j hij
        omega)⟩
    let r : Nat → Reservoir := Nat.rec ⟨id,fun _ _ h => h⟩ (fun _ s => next s)
    let p (i : Nat) : Nat := (r i).val 0
    have stepEq (i k : Nat) : (r (i+1)).val k = (r i).val (thinning (r i) k+1) := rfl
    have nested (i j : Nat) (hij : i ≤ j) (k : Nat) :
        ∃ l, (r j).val k = (r i).val l := by
      induction j generalizing i k with
      | zero =>
        have hi : i = 0 := by omega
        subst i
        exact ⟨k,rfl⟩
      | succ j ihj =>
        by_cases he : i = j+1
        · subst i; exact ⟨k,rfl⟩
        · obtain ⟨l,hl⟩ := ihj i (by omega) (thinning (r j) k+1)
          exact ⟨l,(stepEq j k).trans hl⟩
    have pInc : Inc p := by
      intro i j hij
      obtain ⟨l,hl⟩ := nested (i+1) j (by omega) 0
      change (r i).val 0 < (r j).val 0
      rw [hl,stepEq]
      exact (r i).property _ _ (by omega)
    have firstColor (t : Fin (n+1) → Nat) (ht : TupleInc t) :
        color (fun k => p (t k)) = shade (r (t 0)) := by
      let i := t 0
      have hn (k : Fin n) : i+1 ≤ t k.succ := by
        have := ht 0 k.succ (by simp)
        dsimp [i]
        omega
      let tail (k : Fin n) : Nat := Classical.choose (nested (i+1) (t k.succ) (hn k) 0)
      have tailSpec (k : Fin n) : p (t k.succ) = (r (i+1)).val (tail k) :=
        Classical.choose_spec (nested (i+1) (t k.succ) (hn k) 0)
      have tailInc : TupleInc tail := by
        intro a b hab
        have hp : p (t a.succ) < p (t b.succ) := pInc _ _ (ht _ _ (by simpa using Nat.succ_lt_succ hab))
        rw [tailSpec a,tailSpec b] at hp
        exact (r (i+1)).property.reflect_lt hp
      have hcolor := shadeSpec (r i) tail tailInc
      have htEq : (fun k => p (t k)) = Fin.cases ((r i).val 0)
          (fun k => (r i).val (thinning (r i) (tail k)+1)) := by
        funext k
        refine Fin.cases rfl (fun l => ?_) k
        simpa only [Fin.cases_succ,stepEq] using tailSpec l
      rw [htEq]
      exact hcolor
    obtain ⟨k,hk,b,hb⟩ := infinite_pigeonhole (fun i => shade (r i))
    refine ⟨fun i => p (k i),pInc.comp hk,b,?_⟩
    intro t ht
    exact (firstColor (fun i => k (t i)) (fun i j hij => hk _ _ (ht i j hij))).trans (hb (t 0))

/-- A finite list of tests may have different arities. Thinning a homogeneous
    sequence preserves all earlier tests. -/
structure Test where
  arity : Nat
  color : (Fin arity → Nat) → Bool

def Test.Good (T : Test) (s : Nat → Nat) : Prop :=
  ∃ b, Homogeneous T.color s b

theorem simultaneous_ramsey (tests : List Test) :
    ∃ s : Nat → Nat, Inc s ∧ ∀ T, T ∈ tests → T.Good s := by
  induction tests with
  | nil => exact ⟨id,fun _ _ h => h,by simp⟩
  | cons T tests ih =>
    obtain ⟨s,hs,hold⟩ := ih
    obtain ⟨k,hk,b,hb⟩ := infinite_ramsey T.arity (fun t => T.color (fun i => s (t i)))
    refine ⟨fun i => s (k i),hs.comp hk,?_⟩
    intro Q hQ
    rcases List.mem_cons.mp hQ with rfl | hQ
    · exact ⟨b,hb⟩
    · obtain ⟨c,hc⟩ := hold Q hQ
      exact ⟨c,hc.thin hk⟩

end Holmes.ModelTheory.Ramsey
