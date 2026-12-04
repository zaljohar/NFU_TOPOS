import NFUTopos.Goals
import NFUTopos.DeductiveSpec

namespace NFUTopos
/-- Exact new syntactic consistency endpoint, with the explicit finite
    tableau calculus and the full frozen first-order axiom encodings. -/
def RelativeSyntacticGoal : Prop := Deductive.ConZFC → Deductive.ConTarget
end NFUTopos
