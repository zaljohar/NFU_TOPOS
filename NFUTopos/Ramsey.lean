import Std
namespace NFUTopos
namespace Ramsey

/-- Unbounded subsets of the external standard natural numbers. -/
def Unbounded (S : Nat → Prop) : Prop := ∀ k, ∃ x, k < x ∧ S x

def Increasing : List Nat → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x < y) ∧ Increasing xs

def Homogeneous (S : Nat → Prop) (n : Nat) (color : List Nat → Bool) : Prop :=
  ∃ b : Bool, ∀ xs : List Nat, xs.length = n → Increasing xs →
    (∀ x ∈ xs, S x) → color xs = b

theorem restrict_homogeneous {S T : Nat → Prop} {n : Nat} {color : List Nat → Bool}
    (h : Homogeneous S n color) (hsub : ∀ x, T x → S x) : Homogeneous T n color := by
  obtain ⟨b,hb⟩ := h
  exact ⟨b,fun xs hn hi hm => hb xs hn hi (fun x hx => hsub x (hm x hx))⟩

theorem tail_unbounded {S : Nat → Prop} (h : Unbounded S) (a : Nat) :
    Unbounded (fun x => S x ∧ a < x) := by
  intro k
  obtain ⟨x,hx,hS⟩ := h (max k a)
  exact ⟨x,by omega,hS,by omega⟩

/-- Infinite pigeonhole for two colors, without an internal finiteness claim. -/
theorem pigeonhole (f : Nat → Bool) : ∃ b, Unbounded (fun n => f n = b) := by
  classical
  by_cases ht : Unbounded (fun n => f n = true)
  · exact ⟨true,ht⟩
  · have hex : ∃ k, ∀ n, k < n → f n ≠ true := by
      apply Classical.byContradiction
      intro h
      apply ht
      intro k
      apply Classical.byContradiction
      intro hn
      exact h ⟨k,fun n hk hf => hn ⟨n,hk,hf⟩⟩
    obtain ⟨k,hk⟩ := hex
    refine ⟨false,?_⟩
    intro n
    let z := max k n + 1
    have hkz : k < z := by dsimp [z]; omega
    have hnz : n < z := by dsimp [z]; omega
    refine ⟨z,hnz,?_⟩
    cases hz : f z with
    | false => exact hz
    | true => exact False.elim (hk z hkz hz)

structure Pool where
  carrier : Nat → Prop
  unbounded : Unbounded carrier

structure Step (n : Nat) (color : List Nat → Bool) (k : Nat) (P : Pool) where
  first : Nat
  first_gt : k < first
  first_in : P.carrier first
  next : Pool
  next_sub : ∀ x, next.carrier x → P.carrier x
  next_above : ∀ x, next.carrier x → first < x
  c : Bool
  monochrome : ∀ xs : List Nat, xs.length = n → Increasing xs →
    (∀ x ∈ xs, next.carrier x) → color (first :: xs) = c

/-- Infinite Ramsey theorem for each finite arity and two colors. Proof uses
    a decreasing sequence of unbounded pools and one infinite pigeonhole
    argument. All quantifiers in this combinatorial theorem are external. -/
theorem binary_ramsey (n : Nat) (S : Nat → Prop) (hs : Unbounded S)
    (color : List Nat → Bool) :
    ∃ T : Nat → Prop, Unbounded T ∧ (∀ x, T x → S x) ∧ Homogeneous T n color := by
  classical
  induction n generalizing S color with
  | zero =>
    refine ⟨S,hs,fun _ h => h,color [],?_⟩
    intro xs hlen _ _
    cases xs with
    | nil => rfl
    | cons x xs => simp at hlen
  | succ n ih =>
    have existsStep (k : Nat) (P : Pool) : Nonempty (Step n color k P) := by
      obtain ⟨a,ha,hPa⟩ := P.unbounded k
      obtain ⟨T,hT,hsub,hhom⟩ := ih (fun x => P.carrier x ∧ a < x)
        (tail_unbounded P.unbounded a) (fun xs => color (a::xs))
      obtain ⟨b,hb⟩ := hhom
      exact ⟨⟨a,ha,hPa,⟨T,hT⟩,fun x hx => (hsub x hx).1,
        fun x hx => (hsub x hx).2,b,hb⟩⟩
    let advance (k : Nat) (P : Pool) : Step n color k P := Classical.choice (existsStep k P)
    let pools : Nat → Pool := Nat.rec ⟨S,hs⟩ (fun k P => (advance k P).next)
    let st (k : Nat) : Step n color k (pools k) := advance k (pools k)
    let a (k : Nat) : Nat := (st k).first
    let b (k : Nat) : Bool := (st k).c
    have pool_next (k : Nat) : pools (k+1) = (st k).next := rfl
    have pool_sub (i j : Nat) (hij : i ≤ j) : ∀ x, (pools j).carrier x → (pools i).carrier x := by
      induction j generalizing i with
      | zero =>
        have e : i = 0 := by omega
        subst i
        exact fun _ hx => hx
      | succ j hj =>
        intro x hx
        by_cases e : i = j+1
        · subst i; exact hx
        · have hij' : i ≤ j := by omega
          have hh : (st j).next.carrier x := by rw [← pool_next j]; exact hx
          exact hj i hij' x ((st j).next_sub x hh)
    have a_in (k : Nat) : (pools k).carrier (a k) := (st k).first_in
    have a_gt (k : Nat) : k < a k := (st k).first_gt
    have a_strict (i j : Nat) (hij : i < j) : a i < a j := by
      have hh := pool_sub (i+1) j (by omega) (a j) (a_in j)
      rw [pool_next i] at hh
      exact (st i).next_above (a j) hh
    obtain ⟨c,hc⟩ := pigeonhole b
    let T : Nat → Prop := fun x => ∃ k, b k = c ∧ x = a k
    refine ⟨T,?_,?_,c,?_⟩
    · intro k
      obtain ⟨j,hkj,hbj⟩ := hc k
      exact ⟨a j,Nat.lt_trans hkj (a_gt j),j,hbj,rfl⟩
    · intro x hx
      obtain ⟨j,_,rfl⟩ := hx
      exact pool_sub 0 j (Nat.zero_le j) (a j) (a_in j)
    · intro xs hlen hinc hmem
      cases xs with
      | nil => simp at hlen
      | cons x ys =>
        obtain ⟨k,hbk,hx⟩ := hmem x (by simp)
        have hyslen : ys.length = n := by simp at hlen; exact hlen
        have hysinc : Increasing ys := hinc.2
        have hpool : ∀ y ∈ ys, (st k).next.carrier y := by
          intro y hy
          obtain ⟨j,_,hj⟩ := hmem y (by simp [hy])
          have hxy : x < y := hinc.1 y hy
          rw [hx,hj] at hxy
          have hkj : k < j := by
            apply Classical.byContradiction
            intro hn
            have hjk : j ≤ k := by omega
            by_cases he : j = k
            · subst j; exact (Nat.lt_irrefl _) hxy
            · have hlt := a_strict j k (by omega)
              omega
          have hh := pool_sub (k+1) j (by omega) (a j) (a_in j)
          rw [pool_next k] at hh
          rw [hj]
          exact hh
        have hh := (st k).monochrome ys hyslen hysinc hpool
        change color (a k :: ys) = b k at hh
        rw [hx,hh,hbk]

/-- Simultaneously homogenize any finite list of arities and colorings. -/
theorem simultaneous (tests : List (Nat × (List Nat → Bool))) (S : Nat → Prop)
    (hs : Unbounded S) : ∃ T : Nat → Prop, Unbounded T ∧
      (∀ x, T x → S x) ∧ ∀ q ∈ tests, Homogeneous T q.1 q.2 := by
  induction tests generalizing S with
  | nil => exact ⟨S,hs,fun _ h => h,by simp⟩
  | cons q qs ih =>
    obtain ⟨P,hP,hPS,hq⟩ := binary_ramsey q.1 S hs q.2
    obtain ⟨T,hT,hTP,hqs⟩ := ih P hP
    refine ⟨T,hT,fun x hx => hPS x (hTP x hx),?_⟩
    intro r hr
    simp only [List.mem_cons] at hr
    cases hr with
    | inl e => subst r; exact restrict_homogeneous hq hTP
    | inr hm => exact hqs r hm

end Ramsey
end NFUTopos
