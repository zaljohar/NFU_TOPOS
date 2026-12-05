import Holmes.IndependentReconstruction

namespace Holmes.RankData

open ReferenceTargetSyntax Syntactic
open ModelTheory.ZCSourceSyntax.Relational

universe u
variable {U : Type u} (D : RankData U)

/-- Ambient NFU clauses read as properties of the membership structure.
    Comprehension evaluates the body with all parameters still available. -/
structure AmbientReference : Prop where
  membership : ∀ x a : D.A, D.ambientMember x a → D.ambientSet a
  extensionality : ∀ a b : D.A, D.ambientSet a → D.ambientSet b →
    (∀ x : D.A, D.ambientMember x a ↔ D.ambientMember x b) → a = b
  infinity : D.NFUDedekindInfinity
  choice : HasChoiceSets D.ambientMember D.ambientSet
  comprehension : ∀ φ, (∃ τ, LexStrat τ φ) → ∀ ρ : Val D.A,
    ∃ a : D.A, D.ambientSet a ∧
      ∀ x : D.A, D.ambientMember x a ↔ D.ambientEval (put ρ 0 x) φ

theorem reference_infinity_iff (ρ : Val D.A) :
    D.RefEval ρ infinity ↔ D.NFUDedekindInfinity := by
  refine ⟨?_,fun h => D.reference_infinity h ρ⟩
  simp only [infinity,exF,andF,eval_ex,eval_conj]
  rintro ⟨a,z,g,hm,hz,hi,hn⟩
  have hmap := (D.reference_mapOn _ _ _ _ _ (by decide) (by decide) (by decide)).1 hm
  have shape : D.AmbientMap a a g := by
    simpa (config := { decide := true }) only [put,ite_true,ite_false] using hmap
  have hasMap : ∃ x y, D.BMapOn x y ((put (put (put ρ 0 a) 1 z) 2 g) 2).val := by
    simpa only [put_here] using (show ∃ x y, D.BMapOn x y g.val from ⟨a.val,a.val,shape.2.2⟩)
  have hinj := (D.reference_injective _ _ _ (by decide) hasMap).1 hi
  have hzero : D.Bmem z.val a.val := by
    simpa (config := { decide := true }) only [eval,memF,put,ite_true,ite_false,ambientMember] using hz
  have hnot : ∀ x : D.A, ¬ D.BEdge g.val x.val z.val := by
    simpa (disch := omega) only [allF,negF,eval_neg,eval,D.reference_edge,put_here,put_elsewhere] using hn
  refine ⟨a.val,z.val,g.val,shape.1,hzero,shape.2.2,?_,?_⟩
  · simpa only [put_here] using hinj
  · intro x hx
    exact hnot ⟨x,(BMapOn.edge_in D shape.2.2 hx).1⟩ hx

theorem eval_prefix_elim (E : U → U → Prop) (S : U → Prop)
    (names : List Nat) (φ : NFUFormula) (ρ : Val U) :
    eval E S ρ (names.foldr (fun i p => .all i p) φ) → eval E S ρ φ := by
  induction names with
  | nil => exact id
  | cons i is ih =>
    intro h
    exact ih (by simpa only [put_same] using h (ρ i))

theorem comprehension_reference_iff (φ : NFUFormula) (ρ : Val D.A) :
    D.RefEval ρ (comprehension φ) ↔
      ∀ σ : Val D.A, (∀ j, j ∉ List.range (nameMax φ + 1) → σ j = ρ j) →
        ∃ a : D.A, D.ambientSet a ∧
          ∀ x : D.A, D.ambientMember x a ↔ D.ambientEval (put σ 0 x) φ := by
  -- Prove the unquantified instance first. The witness binder is outside
  -- the complete set of names occurring in the body.
  let a := nameMax φ + 1
  let body := ex a (conj (.set a) (.all 0 (iff (.mem 0 a) φ)))
  have core (σ : Val D.A) :
      D.RefEval σ body ↔ ∃ w : D.A, D.ambientSet w ∧
        ∀ x : D.A, D.ambientMember x w ↔ D.ambientEval (put σ 0 x) φ := by
    have fresh (w x : D.A) :
        D.RefEval (put (put σ a w) 0 x) φ ↔ D.ambientEval (put σ 0 x) φ := by
      rw [← D.reference_eval_agrees]
      apply eval_agree
      intro j hj
      have hn := freeVars_le_nameMax φ j hj
      have hne : j ≠ a := by dsimp [a]; omega
      by_cases hz : j = 0 <;> simp [put,hz,hne]
    have nz : a ≠ 0 := by dsimp [a]; omega
    simp only [body,eval_ex,eval_conj,eval_iff,eval,put_here,
      put_elsewhere _ 0 a _ nz,fresh]
  change D.RefEval ρ (Protected.closeWith (List.range a) body) ↔ _
  have lemmaEval (l : List Nat) (ν : Val D.A) :
      D.RefEval ν (Protected.closeWith l body) ↔
      ∀ σ : Val D.A, (∀ j, j ∉ l → σ j = ν j) → D.RefEval σ body := by
    induction l generalizing ν with
    | nil =>
      constructor
      · intro h σ hσ
        have e : σ = ν := funext (fun j => hσ j (by simp))
        exact e.symm ▸ h
      · intro h
        exact h ν (fun _ _ => rfl)
    | cons i l ih =>
      constructor
      · intro h σ hσ
        apply (ih (put ν i (σ i))).1 (h (σ i)) σ
        intro j hj
        by_cases he : j = i
        · subst j; simp [put]
        · rw [put_elsewhere _ _ _ _ he]
          exact hσ j (by simp [he,hj])
      · intro h x
        apply (ih (put ν i x)).2
        intro σ hσ
        apply h σ
        intro j hj
        have he : j ≠ i := by intro eq; subst j; exact hj (by simp)
        exact (hσ j (fun hmem => hj (List.mem_cons_of_mem _ hmem))).trans
          (put_elsewhere _ _ _ _ he)
  exact (lemmaEval _ _).trans
    ⟨fun h σ hs => (core σ).1 (h σ hs),fun h σ hs => (core σ).2 (h σ hs)⟩

theorem reference_choice_iff (ρ : Val D.A) :
    D.RefEval ρ choice ↔ HasChoiceSets D.ambientMember D.ambientSet := by
  simp (config := { decide := true }) only
    [RefEval,choice,HasChoiceSets,allF,exF,andF,impF,setF,memF,eqF,eval_ex,eval_conj,eval,
      put,ite_true,ite_false,and_imp]

theorem reference_extensionality_iff (ρ : Val D.A) :
    D.RefEval ρ extensionality ↔ ∀ a b : D.A, D.ambientSet a → D.ambientSet b →
      (∀ x : D.A, D.ambientMember x a ↔ D.ambientMember x b) → a = b := by
  simp (config := { decide := true }) only
    [RefEval,extensionality,allF,exF,andF,impF,iffF,setF,memF,eqF,eval_ex,eval_conj,eval_iff,
      eval,put,ite_true,ite_false,and_imp]

theorem target_v1_semantic_adequacy :
    Models D.ambientMember D.ambientSet TargetV1Candidate ↔
      D.AmbientReference ∧ D.ReconstructionReference := by
  let ρ₀ : Val D.A := fun _ => ⟨D.M.empty,D.empty_in⟩
  constructor
  · intro h
    refine ⟨⟨?_,?_,(D.reference_infinity_iff ρ₀).1 (h _ .infinity ρ₀),
      (D.reference_choice_iff ρ₀).1 (h _ .choice ρ₀),?_⟩,
      (D.reference_reconstruction_adequate ρ₀).1 (h _ .reconstruction ρ₀)⟩
    · exact h _ .sethood ρ₀
    · intro a b ha hb he
      exact (D.reference_extensionality_iff ρ₀).1 (h _ .ext ρ₀) a b ha hb he
    · intro φ hs ρ
      exact (D.comprehension_reference_iff φ ρ).1 (h _ (.comprehension φ hs) ρ) ρ
        (fun _ _ => rfl)
  · rintro ⟨h,hrec⟩ p hp ρ
    cases hp with
    | ext => exact (D.reference_extensionality_iff ρ).2 h.extensionality
    | sethood => exact h.membership
    | infinity => exact (D.reference_infinity_iff ρ).2 h.infinity
    | choice => exact (D.reference_choice_iff ρ).2 h.choice
    | comprehension φ hs =>
      exact (D.comprehension_reference_iff φ ρ).2
        (fun σ _ => h.comprehension φ hs σ)
    | reconstruction => exact (D.reference_reconstruction_adequate ρ).2 hrec

end Holmes.RankData
