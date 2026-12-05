import Holmes.ClassicalTactics
import Holmes.Lindenbaum

/-! The truth-lemma half of completeness. Free variables are instantiated
by odd-numbered constant names, and all quantifiers bind even names.
The hypothesis is a syntactic Henkin saturation certificate, not a model
or a semantic consistency premise. Constructing that certificate from the
original Con is a separate remaining theorem. -/
namespace Holmes.Syntactic.Henkin
open Holmes.ModelTheory.ZCSourceSyntax.Relational

def variableName (i : Nat) : Nat := 2*i
def constantName (i : Nat) : Nat := 2*i+1

/-- Replace free occurrences using the current name environment; at every
binder reset the environment locally, so shadowing is handled correctly. -/
def ground (η : Nat → Nat) : F → F
  | .eq i j => .eq (η i) (η j)
  | .mem i j => .mem (η i) (η j)
  | .set i => .set (η i)
  | .bot => .bot
  | .imp p q => .imp (ground η p) (ground η q)
  | .all i p => .all (variableName i) (ground (put η i (variableName i)) p)

def instanceOf (σ : Nat → Nat) (p : F) : F := ground (fun i => constantName (σ i)) p

theorem ground_safe (η : Nat → Nat) (p : F) (i n : Nat) :
    Safe (variableName i) (constantName n) (ground η p) := by
  induction p generalizing η with
  | eq | mem | set | bot => trivial
  | imp p q hp hq => exact ⟨hp _,hq _⟩
  | all j p ih =>
    change variableName j = variableName i ∨
      (variableName j ≠ constantName n ∧ Safe (variableName i) (constantName n)
        (ground (put η j (variableName j)) p))
    exact Or.inr ⟨by simp [variableName,constantName] <;> omega,ih _⟩

/-- Only variable i can currently have the even name of variable i. This
invariant is true for a constant assignment and for the locally reset
binder environments used by ground. -/
theorem subst_ground (p : F) (η : Nat → Nat) (i n : Nat)
    (hη : ∀ j, η j = variableName i → j = i) :
    subst (variableName i) (constantName n) (ground η p) =
      ground (fun j => replaceName (variableName i) (constantName n) (η j)) p := by
  induction p generalizing η with
  | eq | mem | set | bot => rfl
  | imp p q hp hq => simp only [ground,subst,hp η hη,hq η hη]
  | all j p ih =>
    by_cases he : j = i
    · subst j
      simp only [ground,subst,ite_true]
      congr 1
      congr 1
      funext l
      by_cases hl : l = i
      · simp [put,hl]
      · have hne : η l ≠ variableName i := fun h => hl (hη l h)
        simp [put,replaceName,hl,hne]
    · have hname : variableName j ≠ variableName i := by
        simp [variableName] <;> omega
      have hη' : ∀ l, put η j (variableName j) l = variableName i → l = i := by
        intro l hl
        by_cases hlj : l = j
        · exact False.elim (hname (by simpa [put,hlj] using hl))
        · exact hη l (by simpa [put,hlj] using hl)
      simp only [ground,subst,if_neg hname,ih _ hη']
      congr 1
      congr 1
      funext l
      by_cases hl : l = j <;> simp [put,replaceName,hl,hname]

theorem instantiate_ground (p : F) (σ : Nat → Nat) (i n : Nat) :
    subst (variableName i) (constantName n)
      (ground (put (fun j => constantName (σ j)) i (variableName i)) p) =
      instanceOf (put σ i n) p := by
  rw [subst_ground p _ i n (by
    intro j hj
    by_cases he : j = i
    · exact he
    · have bad : constantName (σ j) = variableName i := by simpa [put,he] using hj
      simp [constantName,variableName] at bad
      omega)]
  unfold instanceOf
  congr 1
  funext j
  by_cases he : j = i
  · simp [put,replaceName,he]
  · have hn : constantName (σ j) ≠ variableName i := by simp [constantName,variableName] <;> omega
    simp [put,replaceName,he,hn]

/-- Syntactic saturation laws needed by the relational Henkin model.
`allCounterexample` is the witness condition; the truth lemma below derives
universal satisfaction from it. None of the fields asserts satisfaction in
any structure. They must later be proved for a consistent extension of T. -/
structure Saturated (H : F → Prop) : Prop where
  noFalse : ¬ H .bot
  eqRefl : ∀ n, H (.eq (constantName n) (constantName n))
  eqSymm : ∀ {n m}, H (.eq (constantName n) (constantName m)) → H (.eq (constantName m) (constantName n))
  eqTrans : ∀ {n m k}, H (.eq (constantName n) (constantName m)) →
    H (.eq (constantName m) (constantName k)) → H (.eq (constantName n) (constantName k))
  memCongr : ∀ {n n' m m'}, H (.eq (constantName n) (constantName n')) →
    H (.eq (constantName m) (constantName m')) →
    (H (.mem (constantName n) (constantName m)) ↔ H (.mem (constantName n') (constantName m')))
  setCongr : ∀ {n n'}, H (.eq (constantName n) (constantName n')) →
    (H (.set (constantName n)) ↔ H (.set (constantName n')))
  implication : ∀ p q σ, H (instanceOf σ (.imp p q)) ↔
    (H (instanceOf σ p) → H (instanceOf σ q))
  allInstance : ∀ i p σ n, H (instanceOf σ (.all i p)) →
    H (subst (variableName i) (constantName n)
      (ground (put (fun j => constantName (σ j)) i (variableName i)) p))
  allCounterexample : ∀ i p σ, ¬ H (instanceOf σ (.all i p)) →
    ∃ n, ¬ H (subst (variableName i) (constantName n)
      (ground (put (fun j => constantName (σ j)) i (variableName i)) p))

variable {H : F → Prop} (h : Saturated H)

def constantSetoid : Setoid Nat where
  r n m := H (.eq (constantName n) (constantName m))
  iseqv := ⟨h.eqRefl,h.eqSymm,h.eqTrans⟩

abbrev Carrier := Quotient (constantSetoid h)
def cls (n : Nat) : Carrier h := Quotient.mk _ n

theorem cls_eq (n m : Nat) : cls h n = cls h m ↔ H (.eq (constantName n) (constantName m)) :=
  ⟨fun e => Quotient.exact e,fun e => Quotient.sound (s := constantSetoid h) e⟩

theorem exists_rep (x : Carrier h) : ∃ n, cls h n = x := by
  refine Quotient.ind (motive := fun x => ∃ n, cls h n = x) (fun n => ?_) x
  exact ⟨n,rfl⟩

noncomputable def rep (x : Carrier h) : Nat := Classical.choose (exists_rep h x)
theorem rep_eq (x : Carrier h) : cls h (rep h x) = x := Classical.choose_spec (exists_rep h x)

noncomputable def modelMem (x y : Carrier h) : Prop := H (.mem (constantName (rep h x)) (constantName (rep h y)))
noncomputable def modelSet (x : Carrier h) : Prop := H (.set (constantName (rep h x)))

theorem modelMem_cls (n m : Nat) : modelMem h (cls h n) (cls h m) ↔ H (.mem (constantName n) (constantName m)) :=
  h.memCongr ((cls_eq h _ _).1 (rep_eq h (cls h n))) ((cls_eq h _ _).1 (rep_eq h (cls h m)))

theorem modelSet_cls (n : Nat) : modelSet h (cls h n) ↔ H (.set (constantName n)) :=
  h.setCongr ((cls_eq h _ _).1 (rep_eq h (cls h n)))

private theorem cls_put (σ : Nat → Nat) (i n : Nat) :
    (fun j => cls h (put σ i n j)) = put (fun j => cls h (σ j)) i (cls h n) := by
  funext j
  by_cases he : j = i <;> simp [put,he]

/-- Full truth lemma for the ground syntax, including nested quantifiers.
All semantic quantifiers range over the actual equality quotient. -/
theorem truth_lemma (p : F) (σ : Nat → Nat) :
    eval (modelMem h) (modelSet h) (fun j => cls h (σ j)) p ↔ H (instanceOf σ p) := by
  induction p generalizing σ with
  | eq i j => exact cls_eq h _ _
  | mem i j => exact modelMem_cls h _ _
  | set i => exact modelSet_cls h _
  | bot => exact ⟨False.elim,h.noFalse⟩
  | imp p q hp hq => exact (imp_congr (hp σ) (hq σ)).trans (h.implication p q σ).symm
  | all i p ih =>
    constructor
    · intro hall
      classical
      by_contra hn
      obtain ⟨n,hcounter⟩ := h.allCounterexample i p σ hn
      rw [instantiate_ground] at hcounter
      apply hcounter
      apply (ih (put σ i n)).1
      rw [cls_put]
      exact hall (cls h n)
    · intro ha x
      obtain ⟨n,rfl⟩ := exists_rep h x
      have hi := h.allInstance i p σ n ha
      rw [instantiate_ground] at hi
      have he := (ih (put σ i n)).2 hi
      rw [cls_put] at he
      exact he

/-- A future Henkin-extension theorem must build precisely this certificate
from the original syntactic Con, including the source translation. -/
structure Certificate (T : F → Prop) where
  theory : F → Prop
  saturated : Saturated theory
  containsInstances : ∀ p, T p → ∀ σ : Nat → Nat, theory (instanceOf σ p)

theorem models_of_certificate {T : F → Prop} (C : Certificate T) :
    Models (modelMem C.saturated) (modelSet C.saturated) T := by
  intro p hp ρ
  let σ := fun i => rep C.saturated (ρ i)
  have he : (fun i => cls C.saturated (σ i)) = ρ := funext (fun i => rep_eq C.saturated (ρ i))
  rw [← he]
  exact (truth_lemma C.saturated p σ).2 (C.containsInstances p hp σ)

/-- This is the actual pure source model extracted from syntactic Henkin
saturation. No source set-theoretic operation is an extra input. -/
noncomputable def pure_source_of_certificate (C : Certificate SourceTheory) :
    PureModel (Carrier C.saturated) :=
  pureModel_of_models _ _ (cls C.saturated 0) (models_of_certificate C)

end Holmes.Syntactic.Henkin
