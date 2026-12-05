import Holmes.ElementaryHull

/-! Finiteness of the actual syntax, and freezing free variable assignments.
    These are metasyntactic operations, not extra set-theoretic axioms. -/
namespace Holmes
universe u v w

namespace ModelTheory.HullTerm

theorem exists_finite_support {Symbol : Nat → Type v} {Name : Type u} {U : Type w}
    (t : HullTerm Symbol Name) (ops : ∀ {n}, Symbol n → (Fin n → U) → U) :
    ∃ support : List Name, ∀ g h : Name → U,
      (∀ i, i ∈ support → g i = h i) → t.eval ops g = t.eval ops h := by
  classical
  induction t with
  | generator i =>
    exact ⟨[i], fun g h agree => agree i (by simp)⟩
  | @apply n s args ih =>
    let supports : Fin n → List Name := fun i => Classical.choose (ih i)
    refine ⟨(List.ofFn supports).flatten, ?_⟩
    intro g h agree
    change ops s (fun i => (args i).eval ops g) = ops s (fun i => (args i).eval ops h)
    apply congrArg (ops s)
    funext i
    apply Classical.choose_spec (ih i)
    intro a ha
    apply agree
    exact List.mem_flatten.mpr ⟨supports i, List.mem_ofFn.mpr ⟨i,rfl⟩,ha⟩

end ModelTheory.HullTerm

namespace Term

def params {A : Type u} : Term A → List A
  | .var _ => []
  | .par a => [a]
  | .pair t s => t.params ++ s.params

def freeze {A : Type u} (ρ : Val A) (keep : List Nat) : Term A → Term A
  | .var i => if i ∈ keep then .var i else .par (ρ i)
  | .par a => .par a
  | .pair t s => .pair (t.freeze ρ keep) (s.freeze ρ keep)

theorem map_eval_congr {A : Type u} {B : Type v} (t : Term A)
    (f g : A → B) (p : B → B → B) (ρ : Val B)
    (h : ∀ a, a ∈ t.params → f a = g a) :
    (t.map f).eval p ρ = (t.map g).eval p ρ := by
  induction t with
  | var i => rfl
  | par a => exact h a (by simp [params])
  | pair t s ht hs =>
    simp only [Term.map, Term.eval]
    rw [ht (fun a ha => h a (by simp [params,ha])),
        hs (fun a ha => h a (by simp [params,ha]))]

end Term

/-- Use the live valuation only for protected variables. -/
def mergeVal {A : Type u} {B : Type v} (f : A → B) (ρ : Val A)
    (keep : List Nat) (σ : Val B) : Val B :=
  fun i => if i ∈ keep then σ i else f (ρ i)

theorem mergeVal_cons_put {A : Type u} {B : Type v} (f : A → B) (ρ : Val A)
    (keep : List Nat) (σ : Val B) (i : Nat) (x : B) :
    mergeVal f ρ (i :: keep) (put σ i x) = put (mergeVal f ρ keep σ) i x := by
  funext j
  by_cases h : j = i <;> simp [mergeVal,put,h]

theorem mergeVal_single {A : Type u} {B : Type v} (f : A → B) (ρ : Val A)
    (i : Nat) (σ : Val B) :
    mergeVal f ρ [i] σ = put (fun j => f (ρ j)) i (σ i) := by
  funext j
  by_cases h : j = i <;> simp [mergeVal,put,h]

theorem Term.freeze_eval {A : Type u} {B : Type v} (t : Term A)
    (f : A → B) (ρ : Val A) (keep : List Nat) (p : B → B → B) (σ : Val B) :
    ((t.freeze ρ keep).map f).eval p σ = (t.map f).eval p (mergeVal f ρ keep σ) := by
  induction t with
  | var i => by_cases h : i ∈ keep <;> simp [freeze,map,eval,mergeVal,h]
  | par a => rfl
  | pair t s ht hs => simp [freeze,map,eval,ht,hs]

namespace Formula

def params {A : Type u} : Formula A → List A
  | .eq t s | .mem t s => t.params ++ s.params
  | .bot => []
  | .and p q | .or p q | .imp p q | .iff p q => p.params ++ q.params
  | .not p | .ex _ p | .all _ p => p.params

def freeze {A : Type u} (ρ : Val A) (keep : List Nat) : Formula A → Formula A
  | .eq t s => .eq (t.freeze ρ keep) (s.freeze ρ keep)
  | .mem t s => .mem (t.freeze ρ keep) (s.freeze ρ keep)
  | .bot => .bot
  | .and p q => .and (p.freeze ρ keep) (q.freeze ρ keep)
  | .or p q => .or (p.freeze ρ keep) (q.freeze ρ keep)
  | .imp p q => .imp (p.freeze ρ keep) (q.freeze ρ keep)
  | .iff p q => .iff (p.freeze ρ keep) (q.freeze ρ keep)
  | .not p => .not (p.freeze ρ keep)
  | .ex i p => .ex i (p.freeze ρ (i :: keep))
  | .all i p => .all i (p.freeze ρ (i :: keep))

theorem freeze_eval {A : Type u} {B : Type v} (φ : Formula A)
    (f : A → B) (ρ : Val A) (keep : List Nat) (R : B → B → Prop)
    (q : B → B → B) (σ : Val B) :
    ((φ.freeze ρ keep).map f).eval R q σ ↔
      (φ.map f).eval R q (mergeVal f ρ keep σ) := by
  induction φ generalizing keep σ with
  | eq t s => simp only [freeze,map,eval,Term.freeze_eval]
  | mem t s => simp only [freeze,map,eval,Term.freeze_eval]
  | bot => rfl
  | and p r hp hr => exact and_congr (hp _ _) (hr _ _)
  | or p r hp hr => exact or_congr (hp _ _) (hr _ _)
  | imp p r hp hr => exact imp_congr (hp _ _) (hr _ _)
  | iff p r hp hr => exact iff_congr (hp _ _) (hr _ _)
  | not p hp => exact not_congr (hp _ _)
  | ex i p hp =>
    change (∃ x, ((p.freeze ρ (i :: keep)).map f).eval R q (put σ i x)) ↔
      ∃ x, (p.map f).eval R q (put (mergeVal f ρ keep σ) i x)
    exact exists_congr (fun x => (hp (i :: keep) (put σ i x)).trans (by rw [mergeVal_cons_put]))
  | all i p hp =>
    change (∀ x, ((p.freeze ρ (i :: keep)).map f).eval R q (put σ i x)) ↔
      ∀ x, (p.map f).eval R q (put (mergeVal f ρ keep σ) i x)
    exact forall_congr' (fun x => (hp (i :: keep) (put σ i x)).trans (by rw [mergeVal_cons_put]))

theorem map_eval_congr {A : Type u} {B : Type v} (φ : Formula A)
    (f g : A → B) (R : B → B → Prop) (q : B → B → B) (σ : Val B)
    (h : ∀ a, a ∈ φ.params → f a = g a) :
    (φ.map f).eval R q σ ↔ (φ.map g).eval R q σ := by
  induction φ generalizing σ with
  | eq t s =>
    simp only [Formula.map,Formula.eval]
    rw [t.map_eval_congr f g q σ (fun a ha => h a (by simp [params,ha])),
        s.map_eval_congr f g q σ (fun a ha => h a (by simp [params,ha]))]
  | mem t s =>
    simp only [Formula.map,Formula.eval]
    rw [t.map_eval_congr f g q σ (fun a ha => h a (by simp [params,ha])),
        s.map_eval_congr f g q σ (fun a ha => h a (by simp [params,ha]))]
  | bot => rfl
  | and p r hp hr => exact and_congr (hp _ (fun a ha => h a (by simp [params,ha]))) (hr _ (fun a ha => h a (by simp [params,ha])))
  | or p r hp hr => exact or_congr (hp _ (fun a ha => h a (by simp [params,ha]))) (hr _ (fun a ha => h a (by simp [params,ha])))
  | imp p r hp hr => exact imp_congr (hp _ (fun a ha => h a (by simp [params,ha]))) (hr _ (fun a ha => h a (by simp [params,ha])))
  | iff p r hp hr => exact iff_congr (hp _ (fun a ha => h a (by simp [params,ha]))) (hr _ (fun a ha => h a (by simp [params,ha])))
  | not p hp => exact not_congr (hp _ h)
  | ex i p hp => exact exists_congr (fun x => hp (put σ i x) h)
  | all i p hp => exact forall_congr' (fun x => hp (put σ i x) h)

end Formula

/-- A finite list has a finite enumeration, with a dummy element even when empty. -/
theorem finite_cover {A : Type u} (default : A) (l : List A) :
    ∃ n, ∃ a : Fin (n+1) → A, ∀ x, x ∈ l → ∃ i, a i = x := by
  induction l with
  | nil => exact ⟨0,fun _ => default,by simp⟩
  | cons x xs ih =>
    obtain ⟨n,a,ha⟩ := ih
    refine ⟨n+1,Fin.cases x a,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨0,rfl⟩
    · obtain ⟨i,hi⟩ := ha y hy
      exact ⟨i.succ,hi⟩

/-- Capture-free freezing needs no renaming: the witness name is kept live,
    and every binder protects its own variable while traversing its scope. -/
theorem formula_freeze_except {A : Type u} {B : Type v}
    (φ : Formula A) (i : Nat) (ρ : Val A) :
    ∃ n, ∃ ψ : Formula (Fin n), ∃ a : Fin n → A,
      ∀ (f : A → B) (R : B → B → Prop) (q : B → B → B) (y : B),
        (ψ.map (fun j => f (a j))).eval R q (fun _ => y) ↔
        (φ.map f).eval R q (put (fun j => f (ρ j)) i y) := by
  classical
  let θ := φ.freeze ρ [i]
  obtain ⟨n,a,ha⟩ := finite_cover (ρ i) θ.params
  let index (x : A) : Fin (n+1) :=
    if h : ∃ j, a j = x then Classical.choose h else 0
  have hi : ∀ x, x ∈ θ.params → a (index x) = x := by
    intro x hx
    dsimp [index]
    rw [dif_pos (ha x hx)]
    exact Classical.choose_spec (ha x hx)
  refine ⟨n+1,θ.map index,a,?_⟩
  intro f R q y
  have mapcompT (t : Term A) : (t.map index).map (fun j => f (a j)) = t.map (fun x => f (a (index x))) := by
    induction t with
    | var | par => rfl
    | pair t s ht hs => simp only [Term.map,ht,hs]
  have mapcomp (p : Formula A) : (p.map index).map (fun j => f (a j)) = p.map (fun x => f (a (index x))) := by
    induction p <;> simp_all only [Formula.map,mapcompT]
  rw [mapcomp]
  exact (θ.map_eval_congr _ f R q _ (fun x hx => congrArg f (hi x hx))).trans
    ((φ.freeze_eval f ρ [i] R q (fun _ => y)).trans (by rw [mergeVal_single]))

end Holmes

namespace Holmes
universe u v w

theorem Term.map_comp {A : Type u} {B : Type v} {C : Type w}
    (t : Term A) (f : A → B) (g : B → C) : (t.map f).map g = t.map (fun a => g (f a)) := by
  induction t <;> simp_all only [Term.map]

theorem Formula.map_comp {A : Type u} {B : Type v} {C : Type w}
    (φ : Formula A) (f : A → B) (g : B → C) : (φ.map f).map g = φ.map (fun a => g (f a)) := by
  induction φ <;> simp_all only [Formula.map,Term.map_comp]

@[simp] theorem Term.map_id {A : Type u} (t : Term A) : t.map id = t := by
  induction t <;> simp_all only [Term.map,id]

@[simp] theorem Formula.map_id {A : Type u} (φ : Formula A) : φ.map id = φ := by
  induction φ <;> simp_all only [Formula.map,Term.map_id]

end Holmes
