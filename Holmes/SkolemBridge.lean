import Holmes.FiniteSyntax

/-! Finite-arity Skolem functions for the original represented language.
    The witness laws are derived in any given nonempty model; when passing
    to an enlarged model, they must be preserved as first-order assertions. -/
namespace Holmes.ModelTheory
universe u v

inductive SkolemSymbol : Nat → Type where
  | pair : SkolemSymbol 2
  | witness {n : Nat} (φ : Formula (Fin n)) : SkolemSymbol n

noncomputable def chooseSkolem {U : Type u} (R : U → U → Prop)
    (q : U → U → U) (default : U) :
    ∀ {n}, SkolemSymbol n → (Fin n → U) → U := by
  classical
  intro n symbol args
  cases symbol with
  | pair => exact q (args 0) (args 1)
  | witness φ => exact if h : ∃ y, (φ.map args).eval R q (fun _ => y) then Classical.choose h else default

def SkolemLaws {U : Type u} (R : U → U → Prop) (q : U → U → U)
    (ops : ∀ {n}, SkolemSymbol n → (Fin n → U) → U) : Prop :=
  (∀ x y, ops .pair (Fin.cases x (fun _ => y)) = q x y) ∧
  ∀ n (φ : Formula (Fin n)) (args : Fin n → U),
    (∃ y, (φ.map args).eval R q (fun _ => y)) →
    (φ.map args).eval R q (fun _ => ops (.witness φ) args)

theorem chosenSkolem_laws {U : Type u} (R : U → U → Prop)
    (q : U → U → U) (default : U) : SkolemLaws R q (chooseSkolem R q default) := by
  classical
  constructor
  · intro x y
    rfl
  · intro n φ args h
    change (φ.map args).eval R q (fun _ => (if h' : ∃ y, (φ.map args).eval R q (fun _ => y)
      then Classical.choose h' else default))
    rw [dif_pos h]
    exact Classical.choose_spec h

theorem termHull_witnesses_of_skolem {U : Type u}
    (ops : ∀ {n}, SkolemSymbol n → (Fin n → U) → U)
    (g : Int → U) (R : U → U → Prop) (q : U → U → U)
    (laws : SkolemLaws R q ops) :
    HasExistentialWitnesses (fun x : TermHull ops g => x.val) R q := by
  intro φ i ρ h
  obtain ⟨n,ψ,args,adequate⟩ := formula_freeze_except (B := U) φ i ρ
  obtain ⟨y,hy⟩ := h
  have hex : ∃ z, (ψ.map (fun j => (args j).val)).eval R q (fun _ => z) :=
    ⟨y,(adequate (fun x => x.val) R q y).2 hy⟩
  let b := hullOperation ops g (.witness ψ) args
  have hb := laws.2 n ψ (fun j => (args j).val) hex
  exact ⟨b,(adequate (fun x => x.val) R q b.val).1 hb⟩

theorem termHull_elementary_of_skolem {U : Type u}
    (ops : ∀ {n}, SkolemSymbol n → (Fin n → U) → U) (g : Int → U)
    (R : U → U → Prop) (q : U → U → U) (laws : SkolemLaws R q ops)
    (φ : Formula (TermHull ops g)) (ρ : Val (TermHull ops g)) :
    φ.eval (fun x y => R x.val y.val)
      (fun x y => hullOperation ops g .pair (Fin.cases x (fun _ => y))) ρ ↔
    (φ.map (fun x => x.val)).eval R q (fun j => (ρ j).val) := by
  have hp : (fun x y : U => ops SkolemSymbol.pair (Fin.cases x (fun _ => y))) = q := by
    funext x y
    exact laws.1 x y
  have hw := termHull_witnesses_of_skolem ops g R q laws
  rw [← hp] at hw ⊢
  exact termHull_elementary ops g R .pair hw φ ρ

end Holmes.ModelTheory
