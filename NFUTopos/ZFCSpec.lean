import NFUTopos.Specification
namespace NFUTopos
universe u

/-- Pure first-order membership language, with named binders. -/
inductive ZFFormula where
  | eq : Nat → Nat → ZFFormula
  | mem : Nat → Nat → ZFFormula
  | bot : ZFFormula
  | imp : ZFFormula → ZFFormula → ZFFormula
  | all : Nat → ZFFormula → ZFFormula

namespace ZFFormula
def eval {U : Type u} (m : U → U → Prop) (v : Nat → U) : ZFFormula → Prop
  | .eq i j => v i = v j
  | .mem i j => m (v i) (v j)
  | .bot => False
  | .imp p q => eval m v p → eval m v q
  | .all i p => ∀ x : U, eval m (update v i x) p
end ZFFormula

/-- Model-level ZFC specification. Choice is in the equivalent disjoint-family
    formulation; Separation and Replacement range over the whole pure syntax.
    This is not an arithmetized proof predicate. -/
structure ZFCAxioms {U : Type u} (m : U → U → Prop) : Prop where
  nonempty : Nonempty U
  extensionality : ∀ a b, (∀ x, m x a ↔ m x b) → a = b
  empty : ∃ a, ∀ x, ¬ m x a
  pairing : ∀ a b, ∃ c, ∀ x, m x c ↔ x = a ∨ x = b
  union : ∀ a, ∃ b, ∀ x, m x b ↔ ∃ y, m y a ∧ m x y
  power : ∀ a, ∃ b, ∀ x, m x b ↔ ∀ y, m y x → m y a
  infinity : ∃ a, (∃ e, m e a ∧ ∀ x, ¬ m x e) ∧
    ∀ x, m x a → ∃ y, m y a ∧ ∀ z, m z y ↔ m z x ∨ z = x
  foundation : ∀ a, (∃ x, m x a) → ∃ x, m x a ∧ ∀ y, m y x → ¬ m y a
  separation : ∀ (p : ZFFormula) (v : Nat → U) (i : Nat) (a : U),
    ∃ b, ∀ x, m x b ↔ m x a ∧ p.eval m (update v i x)
  replacement : ∀ (p : ZFFormula) (v : Nat → U) (i j : Nat) (a : U), i ≠ j →
    (∀ x, m x a → ∃ y, p.eval m (update (update v i x) j y) ∧
      ∀ z, p.eval m (update (update v i x) j z) → z = y) →
    ∃ b, ∀ y, m y b ↔ ∃ x, m x a ∧ p.eval m (update (update v i x) j y)
  choice : ∀ a, (∀ x, m x a → ∃ y, m y x) →
    (∀ x y, m x a → m y a → x ≠ y → ∀ z, m z x → ¬ m z y) →
    ∃ c, ∀ x, m x a → ∃ y, m y x ∧ m y c ∧ ∀ z, m z x → m z c → z = y

def HasZFCModel : Prop := ∃ U : Type, ∃ m : U → U → Prop, ZFCAxioms m
end NFUTopos
