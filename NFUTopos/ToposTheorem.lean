import NFUTopos.Exponentials
import NFUTopos.Goals
namespace NFUTopos
universe u
namespace Expansion
variable {U : Type u} {N : Expansion U} (h : N.Axioms)

include h in
theorem no_dominating_object : N.NoDominatingObject := by
  classical
  intro A hA
  obtain ⟨E,R,hE,_,_,pr⟩ := h.pr A hA
  refine ⟨E,hE,?_⟩
  rintro ⟨m,hm⟩
  have hi := injective_of_monic h hm
  obtain ⟨rm,hrm⟩ := raw_of_morphism h hm.1
  obtain ⟨S,hS,hs⟩ := Instances.mono_diag_instance h A R rm
  have hs' : ∀ a, N.mem a S ↔ N.mem a A ∧ ∃ e, N.edge m e a ∧ ¬ N.mem (N.pair e a) R := by
    intro a
    simpa only [raw_edge h hrm] using hs a
  obtain ⟨e,he,hrep,_⟩ := pr S ⟨hS,fun a ha => ((hs' a).1 ha).1⟩
  obtain ⟨a,hea⟩ := (edge_functional h hm.1).2.1 e he
  have ha := (edge_typed h hm.1 hea).2
  by_cases hr : N.mem (N.pair e a) R
  · have hmem := (hrep a ha).2 hr
    obtain ⟨_,e',hm',hn⟩ := (hs' a).1 hmem
    have ee := hi e' e a hm' hea
    exact hn (ee.symm ▸ hr)
  · have hmem := (hs' a).2 ⟨ha,e,hea,hr⟩
    exact hr ((hrep a ha).1 hmem)

include h in
theorem no_domain_set : N.NoDomainSet := by
  rintro ⟨D,hD,hd⟩
  have hobj : N.object D := ⟨hD,fun a ha => (hd a).1 ha⟩
  obtain ⟨B,hB,hn⟩ := no_dominating_object h D hobj
  obtain ⟨g,hg,eg⟩ := inclusion h B D hB hobj (fun a ha => (hd a).2 (hB.2 a ha))
  have hi : N.InjectiveEdges g := by
    intro x y a hx hy
    exact ((eg x a).1 hx).2.trans ((eg y a).1 hy).2.symm
  exact hn ⟨g,monic_of_injective h hg hi⟩

include h in
theorem no_empty_domain_set : N.NoEmptyDomainSet := by
  classical
  rintro ⟨E,hE,he⟩
  obtain ⟨S,_,hs⟩ := all_sets_is_object h
  obtain ⟨D,hD,hd⟩ := Instances.union_instance h E S
  apply no_domain_set h
  refine ⟨D,hD,?_⟩
  intro x
  rw [hd x,he x,hs x]
  constructor
  · rintro (⟨_,hx⟩ | hx)
    · exact hx
    · exact h.f3 x hx
  · intro hx
    by_cases hh : N.isSet x
    · exact Or.inr hh
    · exact Or.inl ⟨fun a ha => hh (h.base.sethood a x ha),hx⟩

include h in
theorem elementary_topos : N.ElementaryTopos := by
  obtain ⟨O,hO,_⟩ := empty_object h
  obtain ⟨T,hT,ht⟩ := singleton_object h O (h.f3 O hO.1)
  exact ⟨category_operations h,⟨T,terminal_of_singleton h hT ht⟩,
    product_cones h,equalizer_cones h,exponential_cones h,classifier_exists h⟩

end Expansion

/-- Exact frozen categorical endpoint, using only the revised axioms. -/
theorem topos_from_axioms_proof : ToposFromAxiomsGoal := by
  intro U N h
  exact ⟨Expansion.elementary_topos h,Expansion.nondegenerate h,
    Expansion.sets_are_objects h,Expansion.all_sets_is_object h,
    Expansion.no_dominating_object h⟩

end NFUTopos
