import Holmes.ClassicalTactics
import Holmes.ReferenceTargetSyntax

/-! A syntactic classical first-order Hilbert calculus for the common
relational language. Con means absence of a finite derivation of falsity;
it is not defined as model existence. This file supplies the soundness
side. Completeness of this exact calculus still needs a Henkin proof or
an independently verified translation to a complete library calculus. -/
namespace Holmes.Syntactic
open Holmes.ModelTheory.ZCSourceSyntax.Relational
universe u
abbrev F := NFUFormula

def freeVars : F → List Nat
  | .eq i j | .mem i j => [i,j]
  | .set i => [i]
  | .bot => []
  | .imp p q => freeVars p ++ freeVars q
  | .all i p => (freeVars p).filter (fun j => j != i)

def replaceName (i j k : Nat) : Nat := if k = i then j else k

def subst (i j : Nat) : F → F
  | .eq a b => .eq (replaceName i j a) (replaceName i j b)
  | .mem a b => .mem (replaceName i j a) (replaceName i j b)
  | .set a => .set (replaceName i j a)
  | .bot => .bot
  | .imp p q => .imp (subst i j p) (subst i j q)
  | .all k p => if k = i then .all k p else .all k (subst i j p)

/-- Ordinary free-for-substitution side condition, with a conservative
    freshness test: when a free i occurs in a scope, no intervening binder
    may capture j. The redundant restriction on scopes where i is absent
    can be removed after the alpha-conversion/completeness bridge. -/
def Safe (i j : Nat) : F → Prop
  | .eq .. | .mem .. | .set .. | .bot => True
  | .imp p q => Safe i j p ∧ Safe i j q
  | .all k p => k = i ∨ (k ≠ j ∧ Safe i j p)

variable {U : Type u} (E : U → U → Prop) (S : U → Prop)

theorem put_shadow (ρ : Val U) (i : Nat) (x y : U) : put (put ρ i x) i y = put ρ i y := by
  funext k
  by_cases h : k = i <;> simp [put,h]

theorem put_commute (ρ : Val U) (i j : Nat) (x y : U) (h : i ≠ j) :
    put (put ρ i x) j y = put (put ρ j y) i x := by
  funext k
  by_cases hi : k = i
  · subst k; simp [put,h]
  · by_cases hj : k = j <;> simp [put,hi,hj,Ne.symm h]

theorem put_same (ρ : Val U) (i : Nat) : put ρ i (ρ i) = ρ := by
  funext k
  by_cases h : k = i <;> simp [put,h]

theorem eval_agree (p : F) (ρ σ : Val U) (h : ∀ i, i ∈ freeVars p → ρ i = σ i) :
    eval E S ρ p ↔ eval E S σ p := by
  induction p generalizing ρ σ with
  | eq i j =>
    simp only [eval]
    rw [h i (by simp [freeVars]),h j (by simp [freeVars])]
  | mem i j =>
    simp only [eval]
    rw [h i (by simp [freeVars]),h j (by simp [freeVars])]
  | set i => simp only [eval]; rw [h i (by simp [freeVars])]
  | bot => rfl
  | imp p q hp hq =>
    exact imp_congr (hp _ _ (fun i hi => h i (by simp [freeVars,hi])))
      (hq _ _ (fun i hi => h i (by simp [freeVars,hi])))
  | all i p ih =>
    apply forall_congr'
    intro x
    apply ih
    intro j hj
    by_cases he : j = i
    · simp [put,he]
    · have hf : j ∈ freeVars (.all i p) := by simp [freeVars,hj,he]
      simp [put,he,h j hf]

theorem eval_vacuous (p : F) (ρ : Val U) (i : Nat) (h : i ∉ freeVars p) (x : U) :
    eval E S (put ρ i x) p ↔ eval E S ρ p := by
  apply eval_agree
  intro j hj
  have he : j ≠ i := by intro e; subst j; exact h hj
  simp [put,he]

theorem eval_subst (p : F) (i j : Nat) (h : Safe i j p) (ρ : Val U) :
    eval E S ρ (subst i j p) ↔ eval E S (put ρ i (ρ j)) p := by
  induction p generalizing ρ with
  | eq a b =>
    have he (k : Nat) : ρ (replaceName i j k) = put ρ i (ρ j) k := by
      by_cases h : k = i <;> simp [replaceName,put,h]
    simp [subst,eval,he]
  | mem a b =>
    have he (k : Nat) : ρ (replaceName i j k) = put ρ i (ρ j) k := by
      by_cases h : k = i <;> simp [replaceName,put,h]
    simp [subst,eval,he]
  | set a => by_cases h : a = i <;> simp [subst,eval,replaceName,put,h]
  | bot => rfl
  | imp p q hp hq => exact imp_congr (hp h.1 ρ) (hq h.2 ρ)
  | all k p ih =>
    by_cases hki : k = i
    · subst k
      simp only [subst,ite_true,eval,put_shadow]
    · have hkj : k ≠ j := (h.resolve_left hki).1
      have hp : Safe i j p := (h.resolve_left hki).2
      simp only [subst,if_neg hki,eval]
      apply forall_congr'
      intro x
      rw [ih hp (put ρ k x)]
      have hjk : j ≠ k := Ne.symm hkj
      have he : put ρ k x j = ρ j := by simp [put,hjk]
      rw [he,put_commute ρ k i x (ρ j) hki]

/-- Finite proof trees, with no semantic-validity rule. The allIntro rule
is global generalization of a theorem, not generalization from an open
assumption. The theory is interpreted under every valuation. -/
inductive Derives (T : F → Prop) : F → Prop where
  | theory {p} : T p → Derives T p
  | K (p q) : Derives T (.imp p (.imp q p))
  | S (p q r) : Derives T (.imp (.imp p (.imp q r)) (.imp (.imp p q) (.imp p r)))
  | classical (p) : Derives T (.imp (.imp (.imp p .bot) .bot) p)
  | allDist (i) (p q) : Derives T (.imp (.all i (.imp p q)) (.imp (.all i p) (.all i q)))
  | allVac (i) (p) : i ∉ freeVars p → Derives T (.imp p (.all i p))
  | allInst (i j) (p) : Safe i j p → Derives T (.imp (.all i p) (subst i j p))
  | eqRefl (i) : Derives T (.eq i i)
  | eqSub (i j) (p) : Safe i j p → Derives T (.imp (.eq i j) (.imp p (subst i j p)))
  | mp {p q} : Derives T (.imp p q) → Derives T p → Derives T q
  | allIntro (i) {p} : Derives T p → Derives T (.all i p)

def Con (T : F → Prop) : Prop := ¬ Derives T .bot

def Models (E : U → U → Prop) (S : U → Prop) (T : F → Prop) : Prop :=
  ∀ p, T p → ∀ ρ : Val U, eval E S ρ p

theorem soundness {T : F → Prop} (hM : Models E S T) {p : F} (d : Derives T p) :
    ∀ ρ : Val U, eval E S ρ p := by
  induction d with
  | theory h => exact hM _ h
  | K p q => exact fun _ hp _ => hp
  | S p q r => exact fun _ h1 h2 hp => h1 hp (h2 hp)
  | classical p =>
    intro ρ h
    classical
    by_contra hn
    exact h hn
  | allDist i p q => exact fun ρ h hp x => h x (hp x)
  | allVac i p h => exact fun ρ hp x => (eval_vacuous E S p ρ i h x).2 hp
  | allInst i j p h => exact fun ρ hp => (eval_subst E S p i j h ρ).2 (hp (ρ j))
  | eqRefl i => exact fun _ => rfl
  | eqSub i j p h =>
    intro ρ he hp
    change ρ i = ρ j at he
    apply (eval_subst E S p i j h ρ).2
    rw [← he,put_same]
    exact hp
  | mp d e hd he => exact fun ρ => hd ρ (he ρ)
  | allIntro i d ih => exact fun ρ x => ih (put ρ i x)

theorem consistent_of_model (point : U) {T : F → Prop} (hM : Models E S T) : Con T := by
  intro d
  exact soundness E S hM d (fun _ => point)

/-- Exact source family in the pure relational language. The sethood
predicate is unused. The target uses that predicate and the same calculus.
These are syntactic statements, but the implication between them is still
open in Lean. -/
abbrev SourceTheory := PureZCLR
abbrev FrozenTargetCandidate := ReferenceTargetSyntax.TargetAxiom

/-- The pure source does not depend on an interpretation of sethood. -/
theorem pure_sethood_irrelevant (S' : U → Prop) {p : F} (h : Pure p) (ρ : Val U) :
    eval E S ρ p ↔ eval E S' ρ p := by
  induction h generalizing ρ with
  | eq | mem | bot => rfl
  | imp hp hq ihp ihq => exact imp_congr (ihp ρ) (ihq ρ)
  | all i hp ih => exact forall_congr' (fun x => ih (put ρ i x))

/-- The output of a future syntactic completeness theorem fits the
    PureModel interface without adding any internal set-theoretic axioms. -/
def pureModel_of_models (point : U) (hM : Models E S SourceTheory) : PureModel U where
  point := point
  E := E
  satisfies := fun p hp ρ => (pure_sethood_irrelevant E S (fun _ => True) (pureZCLR_pure hp) ρ).1
    (hM p hp ρ)

def RequestedRelativeConsistency : Prop := Con SourceTheory → Con FrozenTargetCandidate

end Holmes.Syntactic
