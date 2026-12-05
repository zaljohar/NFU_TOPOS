import Holmes.Logic
import Holmes.Indiscernibles

namespace Holmes

universe u v

def Term.map {A : Type u} {B : Type v} (f : A → B) : Term A → Term B
  | .var i => .var i
  | .par a => .par (f a)
  | .pair s t => .pair (s.map f) (t.map f)

def Formula.map {A : Type u} {B : Type v} (f : A → B) : Formula A → Formula B
  | .eq s t => .eq (s.map f) (t.map f)
  | .mem s t => .mem (s.map f) (t.map f)
  | .bot => .bot
  | .and s t => .and (s.map f) (t.map f)
  | .or s t => .or (s.map f) (t.map f)
  | .not s => .not (s.map f)
  | .imp s t => .imp (s.map f) (t.map f)
  | .iff s t => .iff (s.map f) (t.map f)
  | .ex i s => .ex i (s.map f)
  | .all i s => .all i (s.map f)

namespace ModelTheory

variable {A : Type u} {B : Type v}

theorem map_put (f : A → B) (ρ : Val A) (i : Nat) (x : A) :
    (fun j => f (put ρ i x j)) = put (fun j => f (ρ j)) i (f x) := by
  funext j
  by_cases h : j = i <;> simp [put,h]

theorem term_eval_map (f : A → B) (p : A → A → A) (q : B → B → B)
    (pair : ∀ x y, f (p x y) = q (f x) (f y)) (ρ : Val A) (t : Term A) :
    (t.map f).eval q (fun j => f (ρ j)) = f (t.eval p ρ) := by
  induction t with
  | var | par => rfl
  | pair s t hs ht =>
    simp only [Term.map,Term.eval,hs,ht,pair]

/-- Tarski–Vaught witness condition in the represented membership
    language. The predicate in the premise is an actual syntactic formula. -/
def HasExistentialWitnesses (f : A → B) (R : B → B → Prop)
    (q : B → B → B) : Prop :=
  ∀ (φ : Formula A) (i : Nat) (ρ : Val A),
    (∃ y, (φ.map f).eval R q (put (fun j => f (ρ j)) i y)) →
    ∃ x, (φ.map f).eval R q (put (fun j => f (ρ j)) i (f x))

theorem elementary_of_witnesses (f : A → B)
    (E : A → A → Prop) (R : B → B → Prop)
    (p : A → A → A) (q : B → B → B)
    (injective : ∀ {x y}, f x = f y → x = y)
    (membership : ∀ x y, E x y ↔ R (f x) (f y))
    (pair : ∀ x y, f (p x y) = q (f x) (f y))
    (witnesses : HasExistentialWitnesses f R q)
    (φ : Formula A) (ρ : Val A) :
    φ.eval E p ρ ↔ (φ.map f).eval R q (fun j => f (ρ j)) := by
  induction φ generalizing ρ with
  | eq s t =>
    simp only [Formula.map,Formula.eval,term_eval_map f p q pair]
    exact ⟨congrArg f,injective⟩
  | mem s t =>
    simpa only [Formula.map,Formula.eval,term_eval_map f p q pair] using
      membership (s.eval p ρ) (t.eval p ρ)
  | bot => rfl
  | and s t hs ht => exact and_congr (hs ρ) (ht ρ)
  | or s t hs ht => exact or_congr (hs ρ) (ht ρ)
  | not s hs => exact not_congr (hs ρ)
  | imp s t hs ht => exact imp_congr (hs ρ) (ht ρ)
  | iff s t hs ht => exact iff_congr (hs ρ) (ht ρ)
  | ex i s ih =>
    change (∃ x, s.eval E p (put ρ i x)) ↔
      ∃ y, (s.map f).eval R q (put (fun j => f (ρ j)) i y)
    constructor
    · rintro ⟨x,hx⟩
      refine ⟨f x,?_⟩
      rw [← map_put]
      exact (ih _).1 hx
    · intro hy
      obtain ⟨x,hx⟩ := witnesses s i ρ hy
      rw [← map_put] at hx
      exact ⟨x,(ih _).2 hx⟩
  | all i s ih =>
    change (∀ x, s.eval E p (put ρ i x)) ↔
      ∀ y, (s.map f).eval R q (put (fun j => f (ρ j)) i y)
    constructor
    · intro h y
      classical
      by_cases hy : (s.map f).eval R q (put (fun j => f (ρ j)) i y)
      · exact hy
      · obtain ⟨x,hx⟩ := witnesses (.not s) i ρ ⟨y,hy⟩
        change ¬ (s.map f).eval R q (put (fun j => f (ρ j)) i (f x)) at hx
        rw [← map_put] at hx
        exact (hx ((ih _).1 (h x))).elim
    · intro h x
      apply (ih _).2
      rw [map_put]
      exact h (f x)

universe w

/-- Term hulls are closed under the operations of their signature,
    including nullary symbols. -/
noncomputable def hullOperation {Symbol : Nat → Type w} {U : Type u}
    (operations : ∀ {n}, Symbol n → (Fin n → U) → U) (g : Int → U)
    {n : Nat} (symbol : Symbol n) (args : Fin n → TermHull operations g) :
    TermHull operations g :=
  ⟨operations symbol (fun i => (args i).val),
    .apply symbol (fun i => Classical.choose (args i).property),by
      change operations symbol (fun i => shiftEval operations g 0
        (Classical.choose (args i).property)) = operations symbol (fun i => (args i).val)
      exact congrArg (operations symbol) (funext fun i => Classical.choose_spec (args i).property)⟩

theorem hullShift_operation {Symbol : Nat → Type w} {U : Type u}
    (operations : ∀ {n}, Symbol n → (Fin n → U) → U) (g : Int → U)
    (R : U → U → Prop) (h : AtomicallyIndiscernible operations R g)
    (d : Int) {n : Nat} (symbol : Symbol n) (args : Fin n → TermHull operations g) :
    hullShift operations g d (hullOperation operations g symbol args) =
      hullOperation operations g symbol (fun i => hullShift operations g d (args i)) := by
  let t : HullTerm Symbol Int := .apply symbol (fun i => Classical.choose (args i).property)
  have he : shiftEval operations g 0 t = (hullOperation operations g symbol args).val := by
    change operations symbol (fun i => shiftEval operations g 0
      (Classical.choose (args i).property)) = operations symbol (fun i => (args i).val)
    exact congrArg (operations symbol) (funext fun i => Classical.choose_spec (args i).property)
  let s := Classical.choose (hullOperation operations g symbol args).property
  have hs : shiftEval operations g 0 s = shiftEval operations g 0 t :=
    (Classical.choose_spec (hullOperation operations g symbol args).property).trans he.symm
  apply Subtype.ext
  change shiftEval operations g d s = shiftEval operations g d t
  exact ((shift_atoms operations R g h 0 d s t).1).1 hs

/-- The instance of the witness criterion for the term hull and a
    signature symbol interpreting Kuratowski pairing. -/
theorem termHull_elementary {Symbol : Nat → Type w} {U : Type u}
    (operations : ∀ {n}, Symbol n → (Fin n → U) → U) (g : Int → U)
    (R : U → U → Prop) (pairSymbol : Symbol 2)
    (witnesses : HasExistentialWitnesses
      (fun x : TermHull operations g => x.val) R (fun x y => operations pairSymbol (Fin.cases x (fun _ => y))))
    (φ : Formula (TermHull operations g)) (ρ : Val (TermHull operations g)) :
    φ.eval (fun x y => R x.val y.val) (fun x y => hullOperation operations g pairSymbol (Fin.cases x (fun _ => y))) ρ ↔
      (φ.map (fun x => x.val)).eval R (fun x y => operations pairSymbol (Fin.cases x (fun _ => y)))
        (fun j => (ρ j).val) := by
  apply elementary_of_witnesses
  · exact Subtype.ext
  · exact fun _ _ => Iff.rfl
  · intro x y
    change operations pairSymbol (fun i => ((Fin.cases x (fun _ => y)) : Fin 2 → TermHull operations g) i |>.val) =
      operations pairSymbol (Fin.cases x.val (fun _ => y.val))
    apply congrArg (operations pairSymbol)
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i
  · exact witnesses

end ModelTheory
end Holmes
