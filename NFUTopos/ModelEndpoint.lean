import NFUTopos.ToposTheorem
import NFUTopos.Shift
namespace NFUTopos
universe v w

/-- The exact target follows from the single-model transfer interface.
    This theorem is *conditional*: the existence of this input from an
    arbitrary ZFC model remains to be established in Lean. -/
theorem target_from_presentation {U : Type} {I : Type v} {W : Type w}
    {N : Signature U} {C : RankCut U I} (P : Presentation N C)
    (S : ShiftData N C.internal W) (hn : Nonempty U)
    (hs : ∀ x a, N.mem x a → N.isSet a)
    (he : ∀ a b, N.isSet a → N.isSet b → (∀ x, N.mem x a ↔ N.mem x b) → a = b) :
    HasTargetModel := by
  have ha := P.full_axioms_from_shift S hn hs he
  exact ⟨U,P.expansion,ha,Expansion.products_from_axioms ha,
    Expansion.elementary_topos ha,Expansion.nondegenerate ha,
    Expansion.sets_are_objects ha,Expansion.all_sets_is_object ha,
    Expansion.no_domain_set ha,Expansion.no_empty_domain_set ha,
    Expansion.no_dominating_object ha⟩

end NFUTopos
