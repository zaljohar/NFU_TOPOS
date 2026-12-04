import NFUTopos.Limits
namespace NFUTopos
universe u
namespace Expansion
variable {U : Type u} {N : Expansion U} (h : N.Axioms)

def Image (N : Expansion U) (m a : U) : Prop := ∃ b, N.edge m b a

def CharRel (N : Expansion U) (A m yes no a v : U) : Prop :=
  N.mem a A ∧ ((N.Image m a ∧ v = yes) ∨ (¬ N.Image m a ∧ v = no))

include h in
theorem characteristic_map {A B m Omega yes no : U} (hm : N.morphism B A m)
    (hOmega : N.object Omega) (hy : N.mem yes Omega) (hn : N.mem no Omega) :
    ∃ chi, N.morphism A Omega chi ∧ ∀ a v, N.edge chi a v ↔ N.CharRel A m yes no a v := by
  classical
  obtain ⟨rm,hrm⟩ := raw_of_morphism h hm
  obtain ⟨r,hr,he⟩ := Instances.characteristic_instance h A rm yes no
  have raw : N.Raw r (N.CharRel A m yes no) := by
    refine ⟨hr,?_⟩
    intro z
    rw [he z]
    simp only [raw_edge h hrm]
    constructor
    · rintro ⟨a,ha,hh⟩
      rcases hh with ⟨hi,e⟩ | ⟨hi,e⟩
      · exact ⟨a,yes,⟨ha,Or.inl ⟨hi,rfl⟩⟩,e⟩
      · exact ⟨a,no,⟨ha,Or.inr ⟨hi,rfl⟩⟩,e⟩
    · rintro ⟨a,v,⟨ha,hh⟩,e⟩
      rcases hh with ⟨hi,ev⟩ | ⟨hi,ev⟩
      · exact ⟨a,ha,Or.inl ⟨hi,e.trans (congrArg (N.pair a) ev)⟩⟩
      · exact ⟨a,ha,Or.inr ⟨hi,e.trans (congrArg (N.pair a) ev)⟩⟩
  apply morphism_of_raw h hm.2.1 hOmega raw
  refine ⟨?_,?_,?_⟩
  · rintro a v ⟨ha,hh⟩
    rcases hh with ⟨_,e⟩ | ⟨_,e⟩
    · exact ⟨ha,e.symm ▸ hy⟩
    · exact ⟨ha,e.symm ▸ hn⟩
  · intro a ha
    by_cases hi : N.Image m a
    · exact ⟨yes,ha,Or.inl ⟨hi,rfl⟩⟩
    · exact ⟨no,ha,Or.inr ⟨hi,rfl⟩⟩
  · rintro a v w ⟨_,hv⟩ ⟨_,hw⟩
    rcases hv with ⟨hi,ev⟩ | ⟨hi,ev⟩ <;> rcases hw with ⟨hi',ew⟩ | ⟨hi',ew⟩
    · exact ev.trans ew.symm
    · exact False.elim (hi' hi)
    · exact False.elim (hi hi')
    · exact ev.trans ew.symm

include h in
/-- The usual pullback property for a characteristic map. -/
theorem characteristic_pullback {A B m T Omega truth chi bang c yes : U}
    (hm : N.monic B A m) (hT : N.terminal T) (ht : ∀ x, N.mem x T ↔ x = c)
    (htruth : N.morphism T Omega truth)
    (et : ∀ x v, N.edge truth x v ↔ N.mem x T ∧ v = yes)
    (hchi : N.morphism A Omega chi) (echi : ∀ a, N.edge chi a yes ↔ N.Image m a)
    (hbang : N.morphism B T bang) : N.pullbackCone A T Omega chi truth B m bang := by
  refine ⟨hm.1,hbang,?_,?_⟩
  · intro x v
    constructor
    · rintro ⟨a,ha,hv⟩
      have hv' := (echi a).2 ⟨x,ha⟩
      have ev := (edge_functional h hchi).2.2 a v yes hv hv'
      obtain ⟨t,ht'⟩ := (edge_functional h hbang).2.1 x (edge_typed h hm.1 ha).1
      exact ⟨t,ht',(et t v).2 ⟨(edge_typed h hbang ht').2,ev⟩⟩
    · rintro ⟨t,ht',hv⟩
      obtain ⟨a,ha⟩ := (edge_functional h hm.1).2.1 x (edge_typed h hbang ht').1
      exact ⟨a,ha,((et t v).1 hv).2.symm ▸ (echi a).2 ⟨x,ha⟩⟩
  · intro X a b ha hb hc
    have hrange : ∀ x y, N.edge a x y → ∃ z, N.edge m z y := by
      intro x y hxy
      obtain ⟨t,ht'⟩ := (edge_functional h hb).2.1 x (edge_typed h ha hxy).1
      have htYes := (et t yes).2 ⟨(edge_typed h hb ht').2,rfl⟩
      obtain ⟨y',hy',hyes⟩ := (hc x yes).2 ⟨t,ht',htYes⟩
      have e := (edge_functional h ha).2.2 x y' y hy' hxy
      exact (echi y).1 (e ▸ hyes)
    obtain ⟨g,hg,hu⟩ := factor_monic_image h ha hm hrange
    obtain ⟨b',hb',_⟩ := composition_exists h hg.1 hbang
    have same : b' = b := by
      obtain ⟨k,hk,huniq⟩ := hT.2 X ha.1
      exact (huniq b' hb'.1).trans (huniq b hb).symm
    refine ⟨g,⟨hg.1,hg.2,?_⟩,?_⟩
    · simpa only [same] using hb'.2
    · intro k hk
      exact hu k ⟨hk.1,hk.2.1⟩

include h in
/-- Conversely, a characteristic pullback determines the truth fiber. -/
theorem truth_fiber_of_pullback {A B m T Omega truth chi bang c yes : U}
    (hm : N.morphism B A m) (hT : N.terminal T) (ht : ∀ x, N.mem x T ↔ x = c)
    (htruth : N.morphism T Omega truth)
    (et : ∀ x v, N.edge truth x v ↔ N.mem x T ∧ v = yes)
    (hchi : N.morphism A Omega chi)
    (hp : N.pullbackCone A T Omega chi truth B m bang) :
    ∀ a, N.edge chi a yes ↔ N.Image m a := by
  intro a
  constructor
  · intro hy
    have ha := (edge_typed h hchi hy).1
    obtain ⟨f,hf,fe⟩ := constant_morphism h T A a hT.1 hchi.1 ha
    obtain ⟨g,hg,ge⟩ := constant_morphism h T T c hT.1 hT.1 ((ht c).2 rfl)
    have hc : N.commutes chi f truth g := by
      intro x v
      constructor
      · rintro ⟨a',ha',hv⟩
        obtain ⟨hx,ea⟩ := (fe x a').1 ha'
        subst a'
        have ev := (edge_functional h hchi).2.2 a v yes hv hy
        exact ⟨c,(ge x c).2 ⟨hx,rfl⟩,(et c v).2 ⟨(ht c).2 rfl,ev⟩⟩
      · rintro ⟨c',hc',hv⟩
        obtain ⟨hx,ec⟩ := (ge x c').1 hc'
        have ev := ((et c' v).1 hv).2
        exact ⟨a,(fe x a).2 ⟨hx,rfl⟩,ev.symm ▸ hy⟩
    obtain ⟨k,hk,_⟩ := hp.2.2.2 T f g hf hg hc
    obtain ⟨b,_,hb⟩ := (hk.2.1 c a).1 ((fe c a).2 ⟨(ht c).2 rfl,rfl⟩)
    exact ⟨b,hb⟩
  · rintro ⟨b,hb⟩
    obtain ⟨t,ht'⟩ := (edge_functional h hp.2.1).2.1 b (edge_typed h hm hb).1
    have hv := (et t yes).2 ⟨(edge_typed h hp.2.1 ht').2,rfl⟩
    obtain ⟨a',ha',hy⟩ := (hp.2.2.1 b yes).2 ⟨t,ht',hv⟩
    exact ((edge_functional h hm).2.2 b a' a ha' hb) ▸ hy

include h in
theorem classifier_exists : ∃ T Omega truth, N.classifier T Omega truth := by
  classical
  obtain ⟨o,ho,oe⟩ := empty_object h
  obtain ⟨T,hT,te⟩ := singleton_object h o (h.f3 o ho.1)
  have hterm := terminal_of_singleton h hT te
  have distinct : T ≠ o := by
    intro e
    exact oe o (e ▸ (te o).2 rfl)
  obtain ⟨Omega,hOm,om⟩ := Instances.two_instance h T o
  have hOmega : N.object Omega := by
    refine ⟨hOm,?_⟩
    intro x hx
    rcases (om x).1 hx with e | e
    · exact e.symm ▸ h.f3 T hT.1
    · exact e.symm ▸ h.f3 o ho.1
  obtain ⟨truth,htruth,et⟩ := constant_morphism h T Omega T hT hOmega ((om T).2 (Or.inl rfl))
  refine ⟨T,Omega,truth,hterm,htruth,?_⟩
  intro B A m hm
  obtain ⟨chi,hchi,ec⟩ := characteristic_map h hm.1 hOmega ((om T).2 (Or.inl rfl)) ((om o).2 (Or.inr rfl))
  have ecYes : ∀ a, N.edge chi a T ↔ N.Image m a := by
    intro a
    constructor
    · intro ha
      rcases ((ec a T).1 ha).2 with ⟨hi,_⟩ | ⟨_,e⟩
      · exact hi
      · exact False.elim (distinct e)
    · rintro ⟨b,hb⟩
      exact (ec a T).2 ⟨(edge_typed h hm.1 hb).2,Or.inl ⟨⟨b,hb⟩,rfl⟩⟩
  obtain ⟨bang,hbang,_⟩ := hterm.2 B hm.1.1
  have hp := characteristic_pullback h hm hterm te htruth et hchi ecYes hbang
  refine ⟨chi,⟨hchi,bang,hbang,hp⟩,?_⟩
  rintro chi' ⟨hc',bang',hb',hp'⟩
  have eYes := truth_fiber_of_pullback h hm.1 hterm te htruth et hc' hp'
  apply morphism_pointwise h hc' hchi
  intro a v w hv hw
  by_cases hi : N.Image m a
  · have hv' := (eYes a).2 hi
    have hw' := (ecYes a).2 hi
    exact ((edge_functional h hc').2.2 a v T hv hv').trans ((edge_functional h hchi).2.2 a w T hw hw').symm
  · have ev : v = o := by
      rcases (om v).1 (edge_typed h hc' hv).2 with e | e
      · exact False.elim (hi ((eYes a).1 (e ▸ hv)))
      · exact e
    have ew : w = o := by
      rcases (om w).1 (edge_typed h hchi hw).2 with e | e
      · exact False.elim (hi ((ecYes a).1 (e ▸ hw)))
      · exact e
    exact ev.trans ew.symm
end Expansion
end NFUTopos
