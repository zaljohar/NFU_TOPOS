import NFUTopos.CategorySpec
namespace NFUTopos
universe u
namespace Expansion
variable {U : Type u} {N : Expansion U}

theorem sets_are_objects (h : N.Axioms) : N.AllSetsObjects := by
  intro A hA
  exact ⟨hA.1, fun x hx => h.f3 x (hA.2 x hx)⟩

theorem all_sets_is_object (h : N.Axioms) : N.AllSetsIsObject := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨A, hA, hm⟩ := h.base.comprehension
    (Formula.isSet (Term.var 0)) (fun _ => 0) (fun _ => d) 0 (by trivial)
  have he : ∀ x, N.mem x A ↔ N.isSet x := by
    intro x
    simpa [Formula.eval, Term.eval, update] using hm x
  exact ⟨A, sets_are_objects h A ⟨hA, fun x hx => (he x).1 hx⟩, he⟩

theorem coded_product_object (h : N.Axioms) {A B P : U}
    (hp : N.product A B P) : N.object P := by
  refine ⟨hp.1, ?_⟩
  intro z hz
  obtain ⟨a, b, u, v, _, _, hu, hv, he⟩ := (hp.2 z).1 hz
  rw [he]
  exact h.f4 a u b v hu hv

theorem edge_typed (h : N.Axioms) {A B g a b : U}
    (hg : N.morphism A B g) (hedge : N.edge g a b) : N.mem a A ∧ N.mem b B := by
  obtain ⟨u, v, hu, hv, hm⟩ := hedge
  obtain ⟨a', b', u', v', ha', hb', hu', hv', hp⟩ := hg.2.2.2.1 _ hm
  obtain ⟨hue, hve⟩ := h.base.pair_injective u v u' v' hp
  have hae := (h.f1 a u a' u' hu hu').2 hue
  have hbe := (h.f1 b v b' v' hv hv').2 hve
  rw [hae, hbe]
  exact ⟨ha', hb'⟩

theorem graph_inclusion_of_edges (h : N.Axioms) {A B g k : U}
    (hg : N.morphism A B g) (hk : N.morphism A B k)
    (hedges : ∀ a b, N.edge g a b → N.edge k a b) :
    ∀ z, N.mem z g → N.mem z k := by
  intro z hz
  obtain ⟨a, b, u, v, _, _, hu, hv, hp⟩ := hg.2.2.2.1 z hz
  have hz' : N.mem (N.pair u v) g := by
    rw [← hp]
    exact hz
  have hedge : N.edge g a b := ⟨u, v, hu, hv, hz'⟩
  obtain ⟨u', v', hu', hv', hm⟩ := hedges a b hedge
  have hue := (h.f1 a u a u' hu hu').1 rfl
  have hve := (h.f1 b v b v' hv hv').1 rfl
  rw [hp, hue, hve]
  exact hm

theorem morphism_ext (h : N.Axioms) {A B g k : U}
    (hg : N.morphism A B g) (hk : N.morphism A B k)
    (he : ∀ a b, N.edge g a b ↔ N.edge k a b) : g = k := by
  apply h.base.extensionality g k hg.2.2.1 hk.2.2.1
  intro z
  exact ⟨graph_inclusion_of_edges h hg hk (fun a b => (he a b).1) z,
    graph_inclusion_of_edges h hk hg (fun a b => (he a b).2) z⟩

end Expansion
end NFUTopos
