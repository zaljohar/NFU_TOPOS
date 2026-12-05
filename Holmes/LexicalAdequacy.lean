import Holmes.ReferenceAtomicAdequacy

/-! Direct scoped-type translation. A binder may shadow an earlier name and
choose a different type. This avoids assuming a global alpha-renaming lemma
and proves comprehension for the actual LexStrat reference schema. -/
namespace Holmes.RankData
open Holmes.ReferenceTargetSyntax
open Holmes.ModelTheory.ZCSourceSyntax.Relational
universe u
variable {U : Type u} (D : RankData U)

private theorem scoped_encode_put (τ : Nat → Nat) (ρ : Val U) (i k : Nat) (x : U) :
    D.encodeVal (put τ i k) (put ρ i x) = put (D.encodeVal τ ρ) i (D.down k x) := by
  funext j
  by_cases he : j = i <;> simp [encodeVal,put,he]

noncomputable def lexicalTranslate (D : RankData U) : (φ : NFUFormula) → (τ : Nat → Nat) →
    LexStrat τ φ → Formula U
  | .eq i j, _, _ => .eq (v i) (v j)
  | .mem i j, τ, _ => .and (.mem (v i) (v j))
      (.mem (v j) (k (D.down (τ j) (D.M.power D.lower))))
  | .set i, τ, _ => .mem (v i) (k (D.down (τ i) (D.M.power D.lower)))
  | .bot, _, _ => .bot
  | .imp p q, τ, h => .imp (lexicalTranslate D p τ h.1) (lexicalTranslate D q τ h.2)
  | .all i p, τ, h =>
      let t := Classical.choose h
      .all i (.imp (.mem (v i) (k (D.down t D.rank)))
        (lexicalTranslate D p (put τ i t) (Classical.choose_spec h)))

theorem lexicalTranslate_correct (φ : NFUFormula) (τ : Nat → Nat)
    (h : LexStrat τ φ) (ρ : Val U) :
    (D.lexicalTranslate φ τ h).eval D.M.E D.M.pair (D.encodeVal τ ρ) ↔
      D.nfuEval ρ φ := by
  induction φ generalizing τ ρ with
  | eq i j =>
    have he : τ i = τ j := h
    change (D.down (τ i) (ρ i) = D.down (τ j) (ρ j)) ↔ ρ i = ρ j
    rw [← he,D.down_eq]
  | mem i j =>
    have hn : τ j = τ i + 1 := h
    change (D.M.E (D.down (τ i) (ρ i)) (D.down (τ j) (ρ j)) ∧
      D.M.E (D.down (τ j) (ρ j)) (D.down (τ j) (D.M.power D.lower))) ↔ D.Bmem (ρ i) (ρ j)
    have shift : D.down (τ j) (D.j (ρ i)) = D.down (τ i) (ρ i) := by
      simp only [hn,down,D.left]
    rw [← shift,D.down_preserves,D.down_preserves,D.M.mem_power]
    rfl
  | set i =>
    change D.M.E (D.down (τ i) (ρ i)) (D.down (τ i) (D.M.power D.lower)) ↔ D.BSet (ρ i)
    rw [D.down_preserves,D.M.mem_power]
    rfl
  | bot => rfl
  | imp p q hp hq => exact imp_congr (hp τ h.1 ρ) (hq τ h.2 ρ)
  | all i p ih =>
    let t := Classical.choose h
    have ht : LexStrat (put τ i t) p := Classical.choose_spec h
    change (∀ y, D.M.E (put (D.encodeVal τ ρ) i y i) (D.down t D.rank) →
      (D.lexicalTranslate p (put τ i t) ht).eval D.M.E D.M.pair
        (put (D.encodeVal τ ρ) i y)) ↔ ∀ x, D.In x → D.nfuEval (put ρ i x) p
    have self (y : U) : put (D.encodeVal τ ρ) i y i = y := by simp [put]
    simp only [self]
    -- Use an explicit valuation equality, not a change of the binder's old type.
    constructor
    · intro hall x hx
      apply (ih (put τ i t) ht (put ρ i x)).1
      rw [D.scoped_encode_put]
      exact hall (D.down t x) ((D.down_preserves t x D.rank).2 hx)
    · intro hall y hy
      obtain ⟨x,rfl⟩ := D.down_surjective t y
      rw [← D.scoped_encode_put]
      exact (ih (put τ i t) ht (put ρ i x)).2 (hall x ((D.down_preserves t x D.rank).1 hy))

theorem lexical_comprehension (φ : NFUFormula) (τ : Nat → Nat) (h : LexStrat τ φ)
    (ρ : Val U) : ∃ a, D.In a ∧ D.BSet a ∧
      ∀ x, D.Bmem x a ↔ D.In x ∧ D.nfuEval (put ρ 0 x) φ := by
  obtain ⟨s,hs⟩ := D.M.separation (D.down (τ 0) D.rank)
    (D.lexicalTranslate φ τ h) (D.encodeVal τ ρ)
  obtain ⟨p,hp⟩ := D.down_surjective (τ 0) s
  have spec (x : U) : D.M.E x p ↔ D.In x ∧ D.nfuEval (put ρ 0 x) φ := by
    rw [← D.down_preserves (τ 0) x p,hp,hs,D.down_preserves]
    rw [← D.encodeVal_put]
    change (D.In x ∧ (D.lexicalTranslate φ τ h).eval D.M.E D.M.pair (D.encodeVal τ (put ρ 0 x))) ↔ _
    rw [D.lexicalTranslate_correct]
  have ha := D.rep_set (fun x hx => ((spec x).1 hx).1)
  exact ⟨D.j p,D.bset_in ha,ha,fun x =>
    (D.rep_mem (fun y hy => ((spec y).1 hy).1) x).trans (spec x)⟩

theorem ambient_lexical_comprehension (φ : NFUFormula) (τ : Nat → Nat) (h : LexStrat τ φ)
    (ρ : Val D.Ambient) : ∃ a : D.Ambient, D.ambientSet a ∧
      ∀ x, D.ambientMember x a ↔ D.RefEval (put ρ 0 x) φ := by
  obtain ⟨a,ha,hs,hm⟩ := D.lexical_comprehension φ τ h (fun i => (ρ i).val)
  refine ⟨⟨a,ha⟩,hs,fun x => ?_⟩
  change D.Bmem x.val a ↔ D.RefEval (put ρ 0 x) φ
  rw [hm,D.reference_eval_agrees,D.ambient_eval_correct,ModelTheory.map_put]
  exact ⟨And.right,fun h => ⟨x.property,h⟩⟩

end Holmes.RankData

namespace Holmes.Syntactic
open Holmes.ReferenceTargetSyntax
open Holmes.ModelTheory.ZCSourceSyntax.Relational
universe u

theorem freeVars_le_nameMax (φ : F) (i : Nat) (hi : i ∈ freeVars φ) : i ≤ nameMax φ := by
  induction φ with
  | eq a b | mem a b =>
    simp [freeVars] at hi
    rcases hi with rfl | rfl <;> simp [nameMax,Nat.le_max_left,Nat.le_max_right]
  | set a =>
    change i ≤ a
    exact Nat.le_of_eq (by simpa [freeVars] using hi)
  | bot => simp [freeVars] at hi
  | imp p q hp hq =>
    rcases List.mem_append.mp hi with h | h
    · exact Nat.le_trans (hp h) (Nat.le_max_left _ _)
    · exact Nat.le_trans (hq h) (Nat.le_max_right _ _)
  | all j p ih =>
    exact Nat.le_trans (ih (List.mem_filter.mp hi).1) (Nat.le_max_right _ _)

theorem eval_prefix_all {U : Type u} (E : U → U → Prop) (S : U → Prop)
    (p : F) (h : ∀ ρ : Val U, eval E S ρ p) (names : List Nat) (ρ : Val U) :
    eval E S ρ (names.foldr (fun i q => .all i q) p) := by
  induction names generalizing ρ with
  | nil => exact h ρ
  | cons i rest ih => exact fun x => ih (put ρ i x)

end Holmes.Syntactic

namespace Holmes.RankData
open Holmes.ReferenceTargetSyntax
open Holmes.ModelTheory.ZCSourceSyntax.Relational
universe u
variable {U : Type u} (D : RankData U)

/-- The reference comprehension axiom includes every lexical stratification,
including shadowed binders. No change to the target's schema is required. -/
theorem reference_comprehension (φ : NFUFormula) (h : ∃ τ, LexStrat τ φ) (ρ : Val D.Ambient) :
    D.RefEval ρ (comprehension φ) := by
  obtain ⟨τ,ht⟩ := h
  let a := nameMax φ + 1
  unfold comprehension
  apply Syntactic.eval_prefix_all
  intro σ
  obtain ⟨w,hw,hm⟩ := D.ambient_lexical_comprehension φ τ ht σ
  rw [eval_ex]
  refine ⟨w,?_⟩
  rw [eval_conj]
  have ha : a ≠ 0 := by dsimp [a]; omega
  refine ⟨?_,?_⟩
  · simpa [RefEval,eval,put] using hw
  · intro x
    rw [eval_iff]
    have he : D.RefEval (put (put σ a w) 0 x) φ ↔ D.RefEval (put σ 0 x) φ := by
      apply Syntactic.eval_agree
      intro j hj
      have hj' : j ≠ a := by
        have hb := Syntactic.freeVars_le_nameMax φ j hj
        dsimp [a]
        omega
      by_cases hz : j = 0 <;> simp [put,hz,hj']
    have hx := hm x
    change D.ambientMember x w ↔ D.RefEval (put σ 0 x) φ at hx
    simpa [RefEval,eval,put,ha] using (hx.trans he.symm)

end Holmes.RankData
