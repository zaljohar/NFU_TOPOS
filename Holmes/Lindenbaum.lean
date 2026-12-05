import Holmes.ProofAlgebra

/-! Countable Lindenbaum construction for the original relational syntax.
This is the sentence-decision stage of a Henkin argument, not completeness:
a separate witness-constant extension and its truth lemma are still needed. -/
namespace Holmes.Syntactic
open Holmes.ModelTheory.ZCSourceSyntax.Relational

/-- A finite exhaustion by depth and name bound, with no assumption that
the source theory is decidable. -/
def atoms (n : Nat) : List F :=
  .bot :: ((List.range n).map NFUFormula.set ++
    (List.range n).flatMap (fun i => (List.range n).flatMap (fun j => [.eq i j,.mem i j])))

def formulas : Nat → List F
  | 0 => [.bot]
  | n+1 =>
    let prev := formulas n
    prev ++ atoms (n+1) ++
      ((List.range (n+1)).flatMap (fun i => prev.map (NFUFormula.all i))) ++
      (prev.flatMap (fun p => prev.map (NFUFormula.imp p)))

theorem formulas_step (n : Nat) {p : F} (h : p ∈ formulas n) : p ∈ formulas (n+1) := by
  simp only [formulas]
  simp [h]

theorem formulas_mono {m n : Nat} (hm : m ≤ n) {p : F} (hp : p ∈ formulas m) :
    p ∈ formulas n := by
  induction n with
  | zero =>
    have he : m = 0 := by omega
    simpa [he] using hp
  | succ n ih =>
    by_cases he : m = n+1
    · simpa [he] using hp
    · exact formulas_step n (ih (by omega))

theorem formula_enumerated (p : F) : ∃ n, p ∈ formulas n := by
  induction p with
  | bot => exact ⟨0,by simp [formulas]⟩
  | set i =>
    refine ⟨i+1,?_⟩
    simp [formulas,atoms,List.mem_map,List.mem_range]
  | eq i j =>
    refine ⟨max i j+1,?_⟩
    have hi : i ∈ List.range (max i j+1) := List.mem_range.mpr (by omega)
    have hj : j ∈ List.range (max i j+1) := List.mem_range.mpr (by omega)
    have h : NFUFormula.eq i j ∈ (List.range (max i j+1)).flatMap
        (fun a => (List.range (max i j+1)).flatMap (fun b => [.eq a b,.mem a b])) :=
      List.mem_flatMap.mpr ⟨i,hi,List.mem_flatMap.mpr ⟨j,hj,by simp⟩⟩
    simp [formulas,atoms,h]
  | mem i j =>
    refine ⟨max i j+1,?_⟩
    have hi : i ∈ List.range (max i j+1) := List.mem_range.mpr (by omega)
    have hj : j ∈ List.range (max i j+1) := List.mem_range.mpr (by omega)
    have h : NFUFormula.mem i j ∈ (List.range (max i j+1)).flatMap
        (fun a => (List.range (max i j+1)).flatMap (fun b => [.eq a b,.mem a b])) :=
      List.mem_flatMap.mpr ⟨i,hi,List.mem_flatMap.mpr ⟨j,hj,by simp⟩⟩
    simp [formulas,atoms,h]
  | imp p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    let n := max a b
    have h1 := formulas_mono (show a ≤ n from Nat.le_max_left _ _) ha
    have h2 := formulas_mono (show b ≤ n from Nat.le_max_right _ _) hb
    have h : NFUFormula.imp p q ∈ (formulas n).flatMap (fun x => (formulas n).map (NFUFormula.imp x)) :=
      List.mem_flatMap.mpr ⟨p,h1,List.mem_map.mpr ⟨q,h2,rfl⟩⟩
    exact ⟨n+1,by simp [formulas,h]⟩
  | all i p ih =>
    obtain ⟨a,ha⟩ := ih
    let n := max i a
    have hi : i ∈ List.range (n+1) := List.mem_range.mpr (by dsimp [n]; omega)
    have hp := formulas_mono (show a ≤ n from Nat.le_max_right _ _) ha
    have h : NFUFormula.all i p ∈ (List.range (n+1)).flatMap
        (fun j => (formulas n).map (NFUFormula.all j)) :=
      List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨p,hp,rfl⟩⟩
    exact ⟨n+1,by simp [formulas,h]⟩

noncomputable def decideClosed (T : F → Prop) (p : F) : F → Prop := by
  classical
  exact if Closed p then
    if Con (Extend T p) then Extend T p else Extend T (neg p)
  else T

theorem decideClosed_contains (T : F → Prop) (p q : F) (h : T q) : decideClosed T p q := by
  classical
  unfold decideClosed
  split
  · split <;> exact Or.inl h
  · exact h

theorem decideClosed_consistent {T : F → Prop} (h : Con T) (p : F) : Con (decideClosed T p) := by
  classical
  unfold decideClosed
  split
  · rename_i hp
    split
    · assumption
    · rename_i hn
      exact (con_extend_or_neg h hp).resolve_left hn
  · exact h

theorem decideClosed_decides (T : F → Prop) {p : F} (hp : Closed p) :
    decideClosed T p p ∨ decideClosed T p (neg p) := by
  classical
  unfold decideClosed
  rw [if_pos hp]
  split
  · exact Or.inl (Or.inr rfl)
  · exact Or.inr (Or.inr rfl)

noncomputable def decideList : List F → (F → Prop) → F → Prop
  | [],T => T
  | p::L,T => decideList L (decideClosed T p)

theorem decideList_contains (L : List F) (T : F → Prop) (q : F) (h : T q) : decideList L T q := by
  induction L generalizing T with
  | nil => exact h
  | cons p L ih => exact ih _ (decideClosed_contains T p q h)

theorem decideList_consistent (L : List F) {T : F → Prop} (h : Con T) : Con (decideList L T) := by
  induction L generalizing T with
  | nil => exact h
  | cons p L ih => exact ih (decideClosed_consistent h p)

theorem decideList_decides (L : List F) (T : F → Prop) {p : F} (hp : Closed p) (hm : p ∈ L) :
    decideList L T p ∨ decideList L T (neg p) := by
  induction L generalizing T with
  | nil => simp at hm
  | cons q L ih =>
    rcases List.mem_cons.mp hm with rfl | hL
    · exact (decideClosed_decides T hp).elim
        (fun h => Or.inl (decideList_contains L _ _ h))
        (fun h => Or.inr (decideList_contains L _ _ h))
    · exact ih _ hL

noncomputable def lindenbaumStage (T : F → Prop) : Nat → F → Prop
  | 0 => T
  | n+1 => decideList (formulas n) (lindenbaumStage T n)

theorem stage_mono (T : F → Prop) (m n : Nat) (hm : m ≤ n) (p : F) :
    lindenbaumStage T m p → lindenbaumStage T n p := by
  intro hp
  induction n with
  | zero =>
    have he : m = 0 := by omega
    simpa [he] using hp
  | succ n ih =>
    by_cases he : m = n+1
    · simpa [he] using hp
    · exact decideList_contains (formulas n) _ p (ih (by omega))

theorem stage_con (T : F → Prop) (h : Con T) (n : Nat) : Con (lindenbaumStage T n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact decideList_consistent (formulas n) ih

noncomputable def lindenbaum (T : F → Prop) : F → Prop := fun p => ∃ n, lindenbaumStage T n p

theorem lindenbaum_contains {T : F → Prop} {p : F} (h : T p) : lindenbaum T p := ⟨0,h⟩
theorem lindenbaum_con {T : F → Prop} (h : Con T) : Con (lindenbaum T) :=
  con_chain (stage_mono T) (stage_con T h)

theorem lindenbaum_decides (T : F → Prop) {p : F} (hp : Closed p) :
    lindenbaum T p ∨ lindenbaum T (neg p) := by
  obtain ⟨n,hn⟩ := formula_enumerated p
  exact (decideList_decides (formulas n) (lindenbaumStage T n) hp hn).elim
    (fun h => Or.inl ⟨n+1,h⟩) (fun h => Or.inr ⟨n+1,h⟩)

theorem lindenbaum_closed_theorem {T : F → Prop} (h : Con T) {p : F} (hp : Closed p) :
    Derives (lindenbaum T) p ↔ lindenbaum T p := by
  constructor
  · intro d
    rcases lindenbaum_decides T hp with ht | hf
    · exact ht
    · exact False.elim (lindenbaum_con h (.mp (.theory hf) d))
  · exact Derives.theory

end Holmes.Syntactic
