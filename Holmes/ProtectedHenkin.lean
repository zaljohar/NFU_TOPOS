import Holmes.ProtectedProofs

/-! Finite-stage Henkin scheduling. The only protected names at each stage
are a bounded set of odd names. At the limit all odd names are protected.
The final closure predicate is syntactic provability in that calculus. -/
namespace Holmes.Syntactic.Protected
open Holmes.ModelTheory.ZCSourceSyntax.Relational
open Holmes.Syntactic.Henkin (variableName constantName instanceOf ground)

def OddName (i : Nat) : Prop := i % 2 = 1
def BoundedNames (b : Nat) : Protection := fun i => OddName i ∧ i < b

def EvenBinders : F → Prop
  | .eq .. | .mem .. | .set .. | .bot => True
  | .imp p q => EvenBinders p ∧ EvenBinders q
  | .all i p => ¬ OddName i ∧ EvenBinders p

def ParameterSentence (p : F) : Prop := ClosedOver OddName p ∧ EvenBinders p

theorem odd_constant (n : Nat) : OddName (constantName n) := by
  unfold OddName constantName
  omega

theorem even_variable (n : Nat) : ¬ OddName (variableName n) := by
  unfold OddName variableName
  omega

theorem free_bound (p : F) (i : Nat) (h : i ∈ freeVars p) :
    i ≤ ReferenceTargetSyntax.nameMax p := by
  induction p with
  | eq a b => simp [freeVars] at h; rcases h with rfl | rfl <;> simp [ReferenceTargetSyntax.nameMax,Nat.le_max_left,Nat.le_max_right]
  | mem a b => simp [freeVars] at h; rcases h with rfl | rfl <;> simp [ReferenceTargetSyntax.nameMax,Nat.le_max_left,Nat.le_max_right]
  | set a =>
    change i ≤ a
    exact Nat.le_of_eq (by simpa [freeVars] using h)
  | bot => simp [freeVars] at h
  | imp a b ha hb =>
    rcases List.mem_append.mp h with h | h
    · exact Nat.le_trans (ha h) (Nat.le_max_left _ _)
    · exact Nat.le_trans (hb h) (Nat.le_max_right _ _)
  | all a p ih => exact Nat.le_trans (ih (List.mem_filter.mp h).1) (Nat.le_max_right _ _)

theorem body_bound (i : Nat) (p : F) : ReferenceTargetSyntax.nameMax p ≤
    ReferenceTargetSyntax.nameMax (.all i p) := Nat.le_max_right _ _

theorem safe_odd (p : F) (h : EvenBinders p) (i c : Nat) (hc : OddName c) : Safe i c p := by
  induction p with
  | eq | mem | set | bot => trivial
  | imp p q hp hq => exact ⟨hp h.1,hq h.2⟩
  | all j p ih => exact Or.inr ⟨fun he => by subst j; exact h.1 hc,ih h.2⟩

theorem ground_binders (p : F) (η : Nat → Nat) : EvenBinders (ground η p) := by
  induction p generalizing η with
  | eq | mem | set | bot => trivial
  | imp p q hp hq => exact ⟨hp _,hq _⟩
  | all i p ih => exact ⟨even_variable i,ih _⟩

theorem free_ground (p : F) (η : Nat → Nat) (i : Nat) (h : i ∈ freeVars (ground η p)) :
    ∃ j, j ∈ freeVars p ∧ i = η j := by
  induction p generalizing η with
  | eq a b =>
    simp [ground,freeVars] at h
    rcases h with h | h
    · exact ⟨a,by simp [freeVars],h⟩
    · exact ⟨b,by simp [freeVars],h⟩
  | mem a b =>
    simp [ground,freeVars] at h
    rcases h with h | h
    · exact ⟨a,by simp [freeVars],h⟩
    · exact ⟨b,by simp [freeVars],h⟩
  | set a => exact ⟨a,by simp [freeVars],by simpa [ground,freeVars] using h⟩
  | bot => simp [ground,freeVars] at h
  | imp a b ha hb =>
    simp only [ground,freeVars,List.mem_append] at h
    rcases h with h | h
    · obtain ⟨j,hj,he⟩ := ha η h; exact ⟨j,by simp [freeVars,hj],he⟩
    · obtain ⟨j,hj,he⟩ := hb η h; exact ⟨j,by simp [freeVars,hj],he⟩
  | all a p ih =>
    have hi : i ∈ freeVars (ground (put η a (variableName a)) p) ∧ i ≠ variableName a := by
      simpa [ground,freeVars] using h
    obtain ⟨j,hj,he⟩ := ih _ hi.1
    have hja : j ≠ a := by
      intro eq; subst j
      exact hi.2 (by simpa [put] using he)
    exact ⟨j,by simp [freeVars,hj,hja],by simpa [put,hja] using he⟩

theorem instance_parameter (σ : Nat → Nat) (p : F) : ParameterSentence (instanceOf σ p) := by
  refine ⟨?_,ground_binders _ _⟩
  intro i hi
  obtain ⟨j,_,rfl⟩ := free_ground p (fun j => constantName (σ j)) i hi
  exact odd_constant _

structure Stage where
  bound : Nat
  theory : F → Prop
  closed : ∀ p, theory p → ClosedOver (BoundedNames bound) p
  con : Consistent (BoundedNames bound) theory

def Stage.Contains (A B : Stage) : Prop := ∀ p, A.theory p → B.theory p

def Handled (T : F → Prop) (p : F) : Prop :=
  (T p ∨ T (neg p)) ∧
  ∀ i q, p = .all i q → T p ∨ ∃ n, T (neg (subst i (constantName n) q))

theorem Handled.mono {T T' : F → Prop} {p : F} (h : Handled T p)
    (inc : ∀ q, T q → T' q) : Handled T' p := by
  refine ⟨h.1.elim (fun a => Or.inl (inc _ a)) (fun a => Or.inr (inc _ a)),?_⟩
  intro i q he
  rcases h.2 i q he with h | ⟨n,h⟩
  · exact Or.inl (inc _ h)
  · exact Or.inr ⟨n,inc _ h⟩

theorem advance_exists (A : Stage) (p : F) (hp : ParameterSentence p) :
    ∃ B : Stage, A.Contains B ∧ Handled B.theory p := by
  classical
  let b := max A.bound (ReferenceTargetSyntax.nameMax p + 1)
  let P := BoundedNames b
  have incl : ∀ i, BoundedNames A.bound i → P i :=
    fun i h => ⟨h.1,Nat.lt_of_lt_of_le h.2 (Nat.le_max_left _ _)⟩
  have hc : Consistent P A.theory := protect_more incl A.con
  have hp' : ClosedOver P p := by
    intro i hi
    exact ⟨hp.1 i hi,Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (free_bound p i hi)) (Nat.le_max_right _ _)⟩
  rcases decide_consistent hc hp' with hpos | hneg
  · let B : Stage := ⟨b,Extend A.theory p,fun q h => h.elim
      (fun h i hi => incl i (A.closed q h i hi)) (fun he => by subst q; exact hp'),hpos⟩
    exact ⟨B,fun _ h => Or.inl h,⟨Or.inl (Or.inr rfl),fun _ _ _ => Or.inl (Or.inr rfl)⟩⟩
  · have negclosed : ∀ q, Extend A.theory (neg p) q → ClosedOver P q := by
      intro q h
      rcases h with h | rfl
      · exact fun i hi => incl i (A.closed q h i hi)
      · exact closed_neg hp'
    -- A non-universal sentence needs only the decision. For a negative
    -- universal, reserve a new odd name outside the entire current bound.
    by_cases hu : ∃ i q, p = .all i q
    · obtain ⟨i,q,rfl⟩ := hu
      let n := b
      let c := constantName n
      have hcOdd : OddName c := odd_constant n
      have hb : b ≤ c := by dsimp [c,n,constantName]; omega
      have hcFresh : ¬ P c := fun h => (Nat.not_lt_of_ge hb) h.2
      have hi : ¬ P i := fun h => hp.2.1 h.1
      have hf : c ∉ freeVars q := by
        intro h
        have h1 := free_bound q c h
        have h2 := body_bound i q
        have h3 : ReferenceTargetSyntax.nameMax (.all i q) + 1 ≤ b := Nat.le_max_right _ _
        omega
      have hsafe := safe_odd q hp.2.2 i c hcOdd
      have hnew := fresh_witness hneg hi hcFresh hf hsafe hp' (Proof.theory (Or.inr rfl))
      let B' := c+1
      have incP : ∀ j, reserve P c j → BoundedNames B' j := by
        intro j hj
        rcases hj with hj | rfl
        · have hjb : j < b := hj.2
          exact ⟨hj.1,by dsimp [B']; omega⟩
        · exact ⟨hcOdd,Nat.lt_succ_self _⟩
      let B : Stage := ⟨B',Extend (Extend A.theory (neg (.all i q))) (neg (subst i c q)),
        fun t ht => by
          intro j hj
          apply incP
          rcases ht with ht | rfl
          · exact Or.inl (negclosed t ht j hj)
          · exact closed_neg (closed_subst hp') j hj,
        protect_more incP hnew⟩
      refine ⟨B,fun _ h => Or.inl (Or.inl h),⟨Or.inr (Or.inl (Or.inr rfl)),?_⟩⟩
      intro j r he
      cases he
      exact Or.inr ⟨n,Or.inr rfl⟩
    · let B : Stage := ⟨b,Extend A.theory (neg p),negclosed,hneg⟩
      exact ⟨B,fun _ h => Or.inl h,⟨Or.inr (Or.inr rfl),fun i q h => False.elim (hu ⟨i,q,h⟩)⟩⟩

noncomputable def advance (A : Stage) (p : F) : Stage := by
  classical
  exact if hp : ParameterSentence p then Classical.choose (advance_exists A p hp) else A

theorem advance_contains (A : Stage) (p : F) : A.Contains (advance A p) := by
  classical
  unfold advance
  split
  · exact (Classical.choose_spec (advance_exists A p ‹ParameterSentence p›)).1
  · exact fun _ h => h

theorem advance_handles (A : Stage) (p : F) (hp : ParameterSentence p) :
    Handled (advance A p).theory p := by
  classical
  unfold advance
  rw [dif_pos hp]
  exact (Classical.choose_spec (advance_exists A p hp)).2

noncomputable def advanceList : List F → Stage → Stage
  | [],A => A
  | p::L,A => advanceList L (advance A p)

theorem advanceList_contains (L : List F) (A : Stage) : A.Contains (advanceList L A) := by
  induction L generalizing A with
  | nil => exact fun _ h => h
  | cons p L ih => exact fun q h => ih (advance A p) q (advance_contains A p q h)

theorem advanceList_handles (L : List F) (A : Stage) {p : F}
    (hp : ParameterSentence p) (hm : p ∈ L) : Handled (advanceList L A).theory p := by
  induction L generalizing A with
  | nil => simp at hm
  | cons q L ih =>
    rcases List.mem_cons.mp hm with rfl | hL
    · exact (advance_handles A p hp).mono (advanceList_contains L (advance A p))
    · exact ih (advance A q) hL

noncomputable def stages (A : Stage) : Nat → Stage
  | 0 => A
  | n+1 => advanceList (formulas n) (stages A n)

theorem stages_mono (A : Stage) (m n : Nat) (h : m ≤ n) : (stages A m).Contains (stages A n) := by
  induction n with
  | zero =>
    have he : m = 0 := by omega
    subst m
    exact fun _ h => h
  | succ n ih =>
    by_cases he : m = n+1
    · subst m; exact fun _ h => h
    · exact fun p hp => advanceList_contains (formulas n) (stages A n) p (ih (by omega) p hp)

noncomputable def unionTheory (A : Stage) : F → Prop := fun p => ∃ n, (stages A n).theory p

theorem union_handles (A : Stage) (p : F) (hp : ParameterSentence p) : Handled (unionTheory A) p := by
  obtain ⟨n,hn⟩ := formula_enumerated p
  exact (advanceList_handles (formulas n) (stages A n) hp hn).mono (fun _ h => ⟨n+1,h⟩)

/-- Finite support is proved while protection stays fixed at ALL odd
names, not by pushing earlier proofs across an enlarged protection. -/
theorem proof_at_stage (A : Stage) {p : F} (d : Proof OddName (unionTheory A) p) :
    ∃ n, Proof OddName (stages A n).theory p := by
  induction d with
  | theory h => obtain ⟨n,hn⟩ := h; exact ⟨n,.theory hn⟩
  | K p q => exact ⟨0,.K p q⟩
  | S p q r => exact ⟨0,.S p q r⟩
  | classical p => exact ⟨0,.classical p⟩
  | allDist i p q => exact ⟨0,.allDist i p q⟩
  | allVac i p h => exact ⟨0,.allVac i p h⟩
  | allInst i j p h => exact ⟨0,.allInst i j p h⟩
  | eqRefl i => exact ⟨0,.eqRefl i⟩
  | eqSub i j p h => exact ⟨0,.eqSub i j p h⟩
  | mp _ _ hd he =>
    obtain ⟨m,hm⟩ := hd; obtain ⟨n,hn⟩ := he
    exact ⟨max m n,.mp (weaken (stages_mono A m _ (Nat.le_max_left _ _)) hm)
      (weaken (stages_mono A n _ (Nat.le_max_right _ _)) hn)⟩
  | allIntro i hi _ ih => obtain ⟨n,hn⟩ := ih; exact ⟨n,.allIntro i hi hn⟩

theorem union_consistent (A : Stage) : Consistent OddName (unionTheory A) := by
  intro d
  obtain ⟨n,hn⟩ := proof_at_stage A d
  exact (stages A n).con (transport (fun _ h => h.1) (fun _ h => h) hn)

end Holmes.Syntactic.Protected
