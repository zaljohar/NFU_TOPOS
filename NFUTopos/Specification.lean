import Std

/- Frozen object-language specification. The extra relation F is NOT in Formula.
   Named binders use ordinary shadowing. As usual stratified formulas can first
   be alpha-renamed so that different binders have different variable names. -/
namespace NFUTopos
universe u

structure Signature (U : Type u) where
  mem : U → U → Prop
  isSet : U → Prop
  pair : U → U → U

def update {U : Type u} (v : Nat → U) (i : Nat) (x : U) : Nat → U :=
  fun k => if k = i then x else v k

inductive Term where
  | var : Nat → Term
  | pair : Term → Term → Term
  deriving DecidableEq

namespace Term

def eval {U : Type u} (N : Signature U) (v : Nat → U) : Term → U
  | .var i => v i
  | .pair a b => N.pair (eval N v a) (eval N v b)

def level (t : Nat → Int) : Term → Int
  | .var i => t i
  | .pair a _ => level t a

def wellTyped (t : Nat → Int) : Term → Prop
  | .var _ => True
  | .pair a b => wellTyped t a ∧ wellTyped t b ∧ level t a = level t b

end Term

inductive Formula where
  | eq : Term → Term → Formula
  | mem : Term → Term → Formula
  | isSet : Term → Formula
  | bot : Formula
  | imp : Formula → Formula → Formula
  | all : Nat → Formula → Formula
  deriving DecidableEq

namespace Formula

def eval {U : Type u} (N : Signature U) (v : Nat → U) : Formula → Prop
  | .eq a b => a.eval N v = b.eval N v
  | .mem a b => N.mem (a.eval N v) (b.eval N v)
  | .isSet a => N.isSet (a.eval N v)
  | .bot => False
  | .imp p q => eval N v p → eval N v q
  | .all i p => ∀ x : U, eval N (update v i x) p

def stratified (t : Nat → Int) : Formula → Prop
  | .eq a b => a.wellTyped t ∧ b.wellTyped t ∧ a.level t = b.level t
  | .mem a b => a.wellTyped t ∧ b.wellTyped t ∧ b.level t = a.level t + 1
  | .isSet a => a.wellTyped t
  | .bot => True
  | .imp p q => stratified t p ∧ stratified t q
  | .all _ p => stratified t p

end Formula

def Empty {U : Type u} (N : Signature U) (a : U) : Prop :=
  ∀ x, ¬ N.mem x a

def Subset {U : Type u} (N : Signature U) (a b : U) : Prop :=
  N.isSet a ∧ ∀ x, N.mem x a → N.mem x b

def Comprehension {U : Type u} (N : Signature U) : Prop :=
  ∀ (p : Formula) (t : Nat → Int) (v : Nat → U) (i : Nat),
    p.stratified t → ∃ a, N.isSet a ∧ ∀ x, N.mem x a ↔ p.eval N (update v i x)

structure NFUAxioms {U : Type u} (N : Signature U) : Prop where
  nonempty : Nonempty U
  sethood : ∀ x a, N.mem x a → N.isSet a
  extensionality : ∀ a b, N.isSet a → N.isSet b →
    (∀ x, N.mem x a ↔ N.mem x b) → a = b
  pair_injective : ∀ a b c d, N.pair a b = N.pair c d → a = c ∧ b = d
  comprehension : Comprehension N
  empty_pair : ∀ a b, Empty N a → Empty N b → Empty N (N.pair a b)

structure Expansion (U : Type u) extends Signature U where
  F : U → U → Prop

namespace Expansion
variable {U : Type u} (N : Expansion U)

def domain (x : U) : Prop := ∃ y, N.F x y

def object (A : U) : Prop := N.isSet A ∧ ∀ x, N.mem x A → N.domain x

def F1 : Prop := ∀ a b c d, N.F a b → N.F c d → (a = c ↔ b = d)
def F2 : Prop := ∀ x y, N.F x y → Empty N.toSignature y
def F3 : Prop := ∀ x, N.isSet x → N.domain x
def F4 : Prop := ∀ a b c d, N.F a b → N.F c d → N.domain (N.pair b d)

def LF : Prop := ∀ A, N.object A → ∃ g, N.isSet g ∧ ∀ z,
  N.mem z g ↔ ∃ x y, N.mem x A ∧ N.F x y ∧ z = N.pair x y

def represents (A R e S : U) : Prop :=
  ∀ a, N.mem a A → (N.mem a S ↔ N.mem (N.pair e a) R)

def PR : Prop := ∀ A, N.object A → ∃ E R, N.object E ∧ N.isSet R ∧
  (∀ z, N.mem z R → ∃ e a, N.mem e E ∧ N.mem a A ∧ z = N.pair e a) ∧
  ∀ S, Subset N.toSignature S A → ∃ e, N.mem e E ∧ N.represents A R e S ∧
    ∀ e', N.mem e' E → N.represents A R e' S → e' = e

/-- Coded products are required to be exact, with no nonpair members. -/
def product (A B P : U) : Prop := N.isSet P ∧ ∀ z,
  N.mem z P ↔ ∃ a b u v, N.mem a A ∧ N.mem b B ∧
    N.F a u ∧ N.F b v ∧ z = N.pair u v

def products : Prop := ∀ A B, N.object A → N.object B → ∃ P, N.product A B P

def setOfSets (A : U) : Prop := N.isSet A ∧ ∀ x, N.mem x A → N.isSet x

def ordinaryGraph (A B g : U) : Prop := N.isSet g ∧
  (∀ z, N.mem z g → ∃ a b, N.mem a A ∧ N.mem b B ∧ z = N.pair a b) ∧
  ∀ a, N.mem a A → ∃ b, N.mem b B ∧ N.mem (N.pair a b) g ∧
    ∀ b', N.mem b' B → N.mem (N.pair a b') g → b' = b

def edge (g a b : U) : Prop := ∃ u v, N.F a u ∧ N.F b v ∧ N.mem (N.pair u v) g

def morphism (A B g : U) : Prop := N.object A ∧ N.object B ∧ N.isSet g ∧
  (∀ z, N.mem z g → ∃ a b u v, N.mem a A ∧ N.mem b B ∧
    N.F a u ∧ N.F b v ∧ z = N.pair u v) ∧
  ∀ a, N.mem a A → ∃ b, N.mem b B ∧ N.edge g a b ∧
    ∀ b', N.mem b' B → N.edge g a b' → b' = b

structure Axioms : Prop where
  base : NFUAxioms N.toSignature
  f1 : N.F1
  f2 : N.F2
  f3 : N.F3
  f4 : N.F4
  lf : N.LF
  pr : N.PR

end Expansion
end NFUTopos
