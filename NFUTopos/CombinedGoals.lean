import NFUTopos.SyntacticGoals
import NFUTopos.ETCSCategory

namespace NFUTopos

/-- Both stages hold for a single carrier and a single expansion of NFU.
The ETCS graph presentation is identified with the original coded category. -/
def HasETCSTargetModel : Prop :=
  ∃ (U : Type) (N : Expansion U) (h : N.Axioms),
    N.products ∧ N.ElementaryTopos ∧ N.Nondegenerate ∧ N.AllSetsObjects ∧
    N.AllSetsIsObject ∧ N.NoDomainSet ∧ N.NoEmptyDomainSet ∧ N.NoDominatingObject ∧
    ETCSBridge.GraphAgreement h ∧ (ETCSBridge.theory h).AmbientChoice ∧
    (ETCSBridge.theory h).FourProperties

def RelativeETCSModelGoal : Prop := HasZFCModel → HasETCSTargetModel

/-- The original syntactic target and the stronger semantic conclusion are
obtained from one model constructed from tableau consistency of ZFC. -/
def RelativeETCSConsistencyGoal : Prop :=
  Deductive.ConZFC → Deductive.ConTarget ∧ HasETCSTargetModel

def ConditionalETCSGoal : Prop :=
  ∀ (U : Type) (N : Expansion U) (h : N.Axioms),
    N.ElementaryTopos ∧ ETCSBridge.GraphAgreement h ∧
    ((ETCSBridge.theory h).FourProperties ↔ (ETCSBridge.theory h).AmbientChoice)

def SchemaCoverageGoal : Prop :=
  ∀ (U : Type) (N : Signature U) (p : Formula) (t : Nat → Int), p.stratified t →
    ∃ (d : Nat → Nat) (q : NFUETCS.Formula U), ∀ v : NFUETCS.Val U,
      q.eval (ETCSBridge.lang N) v ↔ p.eval N (fun i => v (d i) i)

end NFUTopos
