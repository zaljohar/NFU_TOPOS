import Holmes.RecoveredFiniteOperations

/-! Semantic reference for the six reconstructed operations. The reference
uses only an equality carrier and its recovered membership relation. -/
namespace Holmes.IndependentReference

universe u
variable {U : Type u} (E : U → U → Prop)

def PairSet (p a b : U) : Prop :=
  ∀ x, E x p ↔ x = a ∨ x = b

def OrderedPair (p a b : U) : Prop :=
  ∃ first second, PairSet E first a a ∧ PairSet E second a b ∧ PairSet E p first second

def FunctionGraph (g a b : U) : Prop :=
  (∀ p, E p g → ∃ x y, E x a ∧ E y b ∧ OrderedPair E p x y) ∧
  ∀ x, E x a →
    ∃ y, (E y b ∧ ∃ p, OrderedPair E p x y ∧ E p g) ∧
      ∀ z, (∃ p, OrderedPair E p x z ∧ E p g) → z = y

structure FiniteOperations : Prop where
  empty : ∃ e, ∀ x, ¬ E x e
  pairing : ∀ a b, ∃ p, PairSet E p a b
  union : ∀ a, ∃ w, ∀ x, E x w ↔ ∃ b, E b a ∧ E x b
  power : ∀ a, ∃ w, ∀ x, E x w ↔ ∀ z, E z x → E z a
  product : ∀ a b, ∃ w, ∀ p, E p w ↔ ∃ x y, E x a ∧ E y b ∧ OrderedPair E p x y
  functionSpace : ∀ a b, ∃ w, ∀ g, E g w ↔ FunctionGraph E g a b

end Holmes.IndependentReference

namespace Holmes.RankData

open IndependentReference ReferenceTargetSyntax
universe u
variable {U : Type u} (D : RankData U)

theorem functionGraph_reference_iff (s g a b : D.A) :
    FunctionGraph (D.ARec s) g a b ↔ D.ARMap s a b g := by
  unfold FunctionGraph ARMap AREdge OrderedPair PairSet ARPair ARUPair
  exact and_congr_right (fun _ => forall_congr' (fun x => imp_congr_right (fun _ =>
    exists_congr (fun y => and_assoc))))

theorem finiteOps_reference_iff (s : D.A) :
    D.ARFiniteOps s ↔ FiniteOperations (D.ARec s) := by
  constructor
  · rintro ⟨empty,pairing,union,power,product,space⟩
    refine ⟨empty,pairing,union,power,product,fun a b => ?_⟩
    obtain ⟨w,hw⟩ := space a b
    exact ⟨w,fun g => (hw g).trans (D.functionGraph_reference_iff s g a b).symm⟩
  · intro h
    refine ⟨h.empty,h.pairing,h.union,h.power,h.product,fun a b => ?_⟩
    obtain ⟨w,hw⟩ := h.functionSpace a b
    exact ⟨w,fun g => (hw g).trans (D.functionGraph_reference_iff s g a b)⟩

theorem reference_finite_operations_adequate (ρ : Val D.A) (s n : Nat) (fresh : s < n) :
    D.RefEval ρ (RFiniteOps s n) ↔ FiniteOperations (D.ARec (ρ s)) :=
  (D.ref_rfiniteops ρ s n fresh).trans (D.finiteOps_reference_iff (ρ s))

end Holmes.RankData
