import Holmes.SyntacticConsistency

/-! Syntactic preparation for completeness of the existing Hilbert calculus.
No model-existence or semantic-validity rule is added. Closed assumptions
permit the ordinary deduction theorem even in the generalization case. -/
namespace Holmes.Syntactic
open Holmes.ModelTheory.ZCSourceSyntax.Relational

def Closed (p : F) : Prop := freeVars p = []
def Extend (T : F → Prop) (p : F) : F → Prop := fun q => T q ∨ q = p

theorem derives_mono {T T' : F → Prop} (h : ∀ p, T p → T' p) {p : F}
    (d : Derives T p) : Derives T' p := by
  induction d with
  | theory ht => exact .theory (h _ ht)
  | K p q => exact .K p q
  | S p q r => exact .S p q r
  | classical p => exact .classical p
  | allDist i p q => exact .allDist i p q
  | allVac i p hp => exact .allVac i p hp
  | allInst i j p hp => exact .allInst i j p hp
  | eqRefl i => exact .eqRefl i
  | eqSub i j p hp => exact .eqSub i j p hp
  | mp _ _ hd he => exact .mp hd he
  | allIntro i _ ih => exact .allIntro i ih

theorem proof_id (T : F → Prop) (p : F) : Derives T (.imp p p) :=
  .mp (.mp (.S p (.imp p p) p) (.K p (.imp p p))) (.K p p)

theorem proof_lift {T : F → Prop} {q : F} (d : Derives T q) (p : F) :
    Derives T (.imp p q) := .mp (.K q p) d

theorem proof_imp_mp {T : F → Prop} {p q r : F}
    (h : Derives T (.imp p (.imp q r))) (d : Derives T (.imp p q)) :
    Derives T (.imp p r) := .mp (.mp (.S p q r) h) d

theorem proof_trans {T : F → Prop} {p q r : F}
    (d : Derives T (.imp p q)) (e : Derives T (.imp q r)) :
    Derives T (.imp p r) := proof_imp_mp (proof_lift e p) d

theorem proof_generalize_through {T : F → Prop} {p q : F}
    (i : Nat) (h : i ∉ freeVars p) (d : Derives T (.imp p q)) :
    Derives T (.imp p (.all i q)) :=
  proof_trans (.allVac i p h) (.mp (.allDist i p q) (.allIntro i d))

theorem closed_neg {p : F} (hp : Closed p) : Closed (neg p) := by
  simp [Closed,neg,freeVars,show freeVars p = [] from hp]

theorem deduction_closed {T : F → Prop} {p q : F} (hp : Closed p)
    (d : Derives (Extend T p) q) : Derives T (.imp p q) := by
  induction d with
  | theory h =>
    rcases h with h | rfl
    · exact proof_lift (.theory h) p
    · exact proof_id T _
  | K a b => exact proof_lift (.K a b) p
  | S a b c => exact proof_lift (.S a b c) p
  | classical a => exact proof_lift (.classical a) p
  | allDist i a b => exact proof_lift (.allDist i a b) p
  | allVac i a h => exact proof_lift (.allVac i a h) p
  | allInst i j a h => exact proof_lift (.allInst i j a h) p
  | eqRefl i => exact proof_lift (.eqRefl i) p
  | eqSub i j a h => exact proof_lift (.eqSub i j a h) p
  | mp _ _ hd he => exact proof_imp_mp hd he
  | allIntro i _ ih => exact proof_generalize_through i (by simp [show freeVars p = [] from hp]) ih

theorem derive_in_extend {T : F → Prop} {p q : F} (d : Derives T (.imp p q)) :
    Derives (Extend T p) q :=
  .mp (derives_mono (fun _ ht => Or.inl ht) d) (.theory (Or.inr rfl))

theorem con_mono {T T' : F → Prop} (h : ∀ p, T p → T' p) (hc : Con T') : Con T :=
  fun d => hc (derives_mono h d)

/-- A closed sentence can be decided while preserving consistency. The
proof uses the existing classical calculus, not a completeness principle. -/
theorem con_extend_or_neg {T : F → Prop} (h : Con T) {p : F} (hp : Closed p) :
    Con (Extend T p) ∨ Con (Extend T (neg p)) := by
  classical
  by_cases hpos : Con (Extend T p)
  · exact Or.inl hpos
  · right
    intro dneg
    have dpos : Derives (Extend T p) .bot := Classical.byContradiction hpos
    have a : Derives T (neg p) := deduction_closed hp dpos
    have b : Derives T (neg (neg p)) := deduction_closed (closed_neg hp) dneg
    exact h (.mp b a)

/-- Every proof uses only finitely many of the theory axioms. -/
theorem finite_axiom_support {T : F → Prop} {p : F} (d : Derives T p) :
    ∃ L : List F, (∀ q, q ∈ L → T q) ∧ Derives (fun q => q ∈ L) p := by
  induction d with
  | @theory a h =>
    refine ⟨[a],?_,.theory (by simp)⟩
    intro q hq
    have he := List.mem_singleton.mp hq
    subst q
    exact h
  | K p q => exact ⟨[],by simp,.K p q⟩
  | S p q r => exact ⟨[],by simp,.S p q r⟩
  | classical p => exact ⟨[],by simp,.classical p⟩
  | allDist i p q => exact ⟨[],by simp,.allDist i p q⟩
  | allVac i p hp => exact ⟨[],by simp,.allVac i p hp⟩
  | allInst i j p hp => exact ⟨[],by simp,.allInst i j p hp⟩
  | eqRefl i => exact ⟨[],by simp,.eqRefl i⟩
  | eqSub i j p hp => exact ⟨[],by simp,.eqSub i j p hp⟩
  | mp _ _ hd he =>
    obtain ⟨A,hA,dA⟩ := hd
    obtain ⟨B,hB,dB⟩ := he
    refine ⟨A++B,?_,.mp (derives_mono (fun _ h => List.mem_append.mpr (Or.inl h)) dA)
      (derives_mono (fun _ h => List.mem_append.mpr (Or.inr h)) dB)⟩
    intro q hq
    rcases List.mem_append.mp hq with h | h
    · exact hA q h
    · exact hB q h
  | allIntro i _ ih =>
    obtain ⟨L,hL,dL⟩ := ih
    exact ⟨L,hL,.allIntro i dL⟩

theorem finite_in_chain {T : Nat → F → Prop}
    (mono : ∀ m n, m ≤ n → ∀ p, T m p → T n p)
    (L : List F) (h : ∀ p, p ∈ L → ∃ n, T n p) :
    ∃ n, ∀ p, p ∈ L → T n p := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons p L ih =>
    obtain ⟨a,ha⟩ := h p (by simp)
    obtain ⟨b,hb⟩ := ih (fun q hq => h q (by simp [hq]))
    refine ⟨max a b,fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact mono a _ (Nat.le_max_left _ _) _ ha
    · exact mono b _ (Nat.le_max_right _ _) q (hb q hq)

theorem con_chain {T : Nat → F → Prop}
    (mono : ∀ m n, m ≤ n → ∀ p, T m p → T n p)
    (hc : ∀ n, Con (T n)) : Con (fun p => ∃ n, T n p) := by
  intro d
  obtain ⟨L,hL,dL⟩ := finite_axiom_support d
  obtain ⟨n,hn⟩ := finite_in_chain mono L hL
  exact hc n (derives_mono hn dL)

end Holmes.Syntactic
