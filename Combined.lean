import Solution
import NFUTopos.CombinedGoals
import NFUTopos.ETCSChoice
import NFUTopos.ETCSCoverage
import AuditNFUETCS

/-!
# From consistency of ZFC to an NFU F topos with four ETCS properties

The original endpoints are imported from Solution. The combined model theorem
reuses the original closed-shift witness so the topos and the ETCS properties
hold in the same NFU expansion. Splitting Choice in this witness comes from
the internal ZFC choice set for the disjoint fibers of each graph.
-/
namespace NFUTopos

theorem etcs_from_axioms : ConditionalETCSGoal := by
  intro U N h
  exact ⟨Expansion.elementary_topos h,ETCSBridge.graph_agreement h,
    (ETCSBridge.theory h).four_properties_iff_choice⟩

theorem relative_etcs_model : RelativeETCSModelGoal := by
  intro h
  obtain ⟨W,m,d,⟨s⟩⟩ := ZFCConcrete.exists_shift_frame h
  let N := d.presentation.expansion
  have hN : N.Axioms :=
    d.presentation.full_axioms_from_shift s.shiftData d.nonempty d.sethood d.extensionality
  have choice := d.ambient_choice hN
  exact ⟨d.El,N,hN,Expansion.products_from_axioms hN,Expansion.elementary_topos hN,
    Expansion.nondegenerate hN,Expansion.sets_are_objects hN,Expansion.all_sets_is_object hN,
    Expansion.no_domain_set hN,Expansion.no_empty_domain_set hN,Expansion.no_dominating_object hN,
    ETCSBridge.graph_agreement hN,choice,(ETCSBridge.theory hN).four_properties choice⟩

theorem relative_etcs_consistency : RelativeETCSConsistencyGoal := by
  intro h
  have hm := relative_etcs_model (Deductive.hasZFCModel_of_con h)
  have hc : Deductive.ConTarget := by
    obtain ⟨U,N,hN,_⟩ := hm
    exact Deductive.conTarget_of_axioms hN
  exact ⟨hc,hm⟩

theorem etcs_schema_coverage : SchemaCoverageGoal :=
  fun _ => ETCSBridge.frozen_formula_covers

end NFUTopos
