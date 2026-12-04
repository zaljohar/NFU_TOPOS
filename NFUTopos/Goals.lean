import NFUTopos.ZFCSpec
import NFUTopos.CategorySpec
namespace NFUTopos

def HasTargetModel : Prop := ∃ U : Type, ∃ N : Expansion U,
  N.Axioms ∧ N.products ∧ N.ElementaryTopos ∧ N.Nondegenerate ∧
  N.AllSetsObjects ∧ N.AllSetsIsObject ∧ N.NoDomainSet ∧ N.NoEmptyDomainSet ∧ N.NoDominatingObject

/-- FROZEN MODEL-EXISTENCE ENDPOINT. Not the yet-unencoded syntactic
    consistency statement. No proof of this proposition is supplied in V0.1. -/
def RelativeModelGoal : Prop := HasZFCModel → HasTargetModel

/-- Separate theorem target: the topos follows from the exact axioms, not
    only from the special rank-cut model. -/
def ToposFromAxiomsGoal : Prop := ∀ (U : Type) (N : Expansion U), N.Axioms →
  N.ElementaryTopos ∧ N.Nondegenerate ∧ N.AllSetsObjects ∧ N.AllSetsIsObject ∧ N.NoDominatingObject
end NFUTopos
