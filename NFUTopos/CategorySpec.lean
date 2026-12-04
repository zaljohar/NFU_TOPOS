import NFUTopos.Specification
namespace NFUTopos
universe u

/-- Unique witness, written explicitly to keep the specification core-only. -/
def UniqueWitness {U : Type u} (p : U → Prop) : Prop :=
  ∃ x, p x ∧ ∀ y, p y → y = x

namespace Expansion
variable {U : Type u} (N : Expansion U)

def compositeEdge (g f x z : U) : Prop := ∃ y, N.edge f x y ∧ N.edge g y z

def compEquals (g f h : U) : Prop := ∀ x z, N.edge h x z ↔ N.compositeEdge g f x z

def identityGraph (A i : U) : Prop := N.morphism A A i ∧
  ∀ x y, N.edge i x y ↔ N.mem x A ∧ x = y

def categoryOperations : Prop :=
  (∀ A, N.object A → UniqueWitness (N.identityGraph A)) ∧
  (∀ A B C f g, N.morphism A B f → N.morphism B C g →
    UniqueWitness (fun h => N.morphism A C h ∧ N.compEquals g f h))

def terminal (T : U) : Prop := N.object T ∧
  ∀ X, N.object X → UniqueWitness (N.morphism X T)

def initial (O : U) : Prop := N.object O ∧
  ∀ X, N.object X → UniqueWitness (N.morphism O X)

def productCone (A B P p q : U) : Prop := N.morphism P A p ∧ N.morphism P B q ∧
  ∀ X f g, N.morphism X A f → N.morphism X B g →
    UniqueWitness (fun h => N.morphism X P h ∧ N.compEquals p h f ∧ N.compEquals q h g)

def commutes (g f k h : U) : Prop :=
  ∀ x z, N.compositeEdge g f x z ↔ N.compositeEdge k h x z

def equalizerCone (A B f g E e : U) : Prop := N.morphism E A e ∧ N.commutes f e g e ∧
  ∀ X h, N.morphism X A h → N.commutes f h g h →
    UniqueWitness (fun u => N.morphism X E u ∧ N.compEquals e u h)

def monic (B A m : U) : Prop := N.morphism B A m ∧
  ∀ X f g, N.morphism X B f → N.morphism X B g → N.commutes m f m g → f = g

def pullbackCone (A B C f g P p q : U) : Prop :=
  N.morphism P A p ∧ N.morphism P B q ∧ N.commutes f p g q ∧
  ∀ X a b, N.morphism X A a → N.morphism X B b → N.commutes f a g b →
    UniqueWitness (fun h => N.morphism X P h ∧ N.compEquals p h a ∧ N.compEquals q h b)

def classifier (T Omega truth : U) : Prop := N.terminal T ∧ N.morphism T Omega truth ∧
  ∀ B A m, N.monic B A m →
    UniqueWitness (fun chi => N.morphism A Omega chi ∧
      ∃ bang, N.morphism B T bang ∧ N.pullbackCone A T Omega chi truth B m bang)

def exponential (A B E P p q ev : U) : Prop :=
  N.productCone E A P p q ∧ N.morphism P B ev ∧
  ∀ X Q r s f, N.productCone X A Q r s → N.morphism Q B f →
    UniqueWitness (fun h => N.morphism X E h ∧
      ∃ k, N.morphism Q P k ∧ N.commutes p k h r ∧
        N.compEquals q k s ∧ N.compEquals ev k f)

/-- Finite limits by terminal, binary products, and equalizers; exponentials
    and classifier stated via their full universal properties. The category
    laws are to be derived using extensionality and relational composition. -/
def ElementaryTopos : Prop := N.categoryOperations ∧
  (∃ T, N.terminal T) ∧
  (∀ A B, N.object A → N.object B → ∃ P p q, N.productCone A B P p q) ∧
  (∀ A B f g, N.morphism A B f → N.morphism A B g → ∃ E e, N.equalizerCone A B f g E e) ∧
  (∀ A B, N.object A → N.object B → ∃ E P p q ev, N.exponential A B E P p q ev) ∧
  (∃ T Omega truth, N.classifier T Omega truth)

def Nondegenerate : Prop := ∃ O T, N.initial O ∧ N.terminal T ∧
  ¬ ∃ f, N.morphism T O f

def AllSetsObjects : Prop := ∀ A, N.setOfSets A → N.object A

def AllSetsIsObject : Prop := ∃ A, N.object A ∧ ∀ x, N.mem x A ↔ N.isSet x

def NoDomainSet : Prop := ¬ ∃ A, N.isSet A ∧ ∀ x, N.mem x A ↔ N.domain x

def NoDominatingObject : Prop := ∀ A, N.object A → ∃ B, N.object B ∧ ¬ ∃ g, N.monic B A g

def NoEmptyDomainSet : Prop := ¬ ∃ A, N.isSet A ∧ ∀ x,
  N.mem x A ↔ Empty N.toSignature x ∧ N.domain x

end Expansion
end NFUTopos
