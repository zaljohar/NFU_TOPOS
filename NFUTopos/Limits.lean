import NFUTopos.Products
namespace NFUTopos
universe u
namespace Expansion
variable {U : Type u} {N : Expansion U} (h : N.Axioms)

theorem subobject_closed (_h : N.Axioms) {A E : U} (hA : N.object A) (hE : N.isSet E)
    (he : ∀ x, N.mem x E → N.mem x A) : N.object E :=
  ⟨hE,fun x hx => hA.2 x (he x hx)⟩

include h in
theorem morphism_pointwise {A B f g : U} (hf : N.morphism A B f) (hg : N.morphism A B g)
    (hh : ∀ a b c, N.edge f a b → N.edge g a c → b = c) : f = g := by
  have ff := edge_functional h hf
  have fg := edge_functional h hg
  apply morphism_ext h hf hg
  intro a b
  constructor
  · intro hb
    obtain ⟨c,hc⟩ := fg.2.1 a (ff.1 a b hb).1
    exact (hh a b c hb hc).symm ▸ hc
  · intro hb
    obtain ⟨c,hc⟩ := ff.2.1 a (fg.1 a b hb).1
    exact (hh a c b hc hb) ▸ hc

include h in
theorem restrict_codomain {X A E f : U} (hf : N.morphism X A f) (hE : N.object E)
    (hh : ∀ x a, N.edge f x a → N.mem a E) :
    ∃ g, N.morphism X E g ∧ ∀ x a, N.edge g x a ↔ N.edge f x a := by
  obtain ⟨r,hr⟩ := raw_of_morphism h hf
  have ff := edge_functional h hf
  exact morphism_of_raw h hf.1 hE hr
    ⟨fun x a ha => ⟨(ff.1 x a ha).1,hh x a ha⟩,ff.2.1,ff.2.2⟩

include h in
theorem equalizer_cones : ∀ A B f g, N.morphism A B f → N.morphism A B g →
    ∃ E e, N.equalizerCone A B f g E e := by
  intro A B f g hf hg
  obtain ⟨rf,hrf⟩ := raw_of_morphism h hf
  obtain ⟨rg,hrg⟩ := raw_of_morphism h hg
  obtain ⟨E,hE,he⟩ := Instances.equalizer_instance h A rf rg
  have eMem : ∀ x, N.mem x E ↔ N.mem x A ∧ ∃ b, N.edge f x b ∧ N.edge g x b := by
    intro x
    rw [he x]
    simp only [raw_edge h hrf,raw_edge h hrg]
  have eObj := subobject_closed h hf.1 hE (fun x hx => ((eMem x).1 hx).1)
  obtain ⟨e,hei,ee⟩ := inclusion h E A eObj hf.1 (fun x hx => ((eMem x).1 hx).1)
  refine ⟨E,e,hei,?_,?_⟩
  · intro x y
    constructor
    · rintro ⟨a,hxa,hay⟩
      obtain ⟨hx,ea⟩ := (ee x a).1 hxa
      subst a
      obtain ⟨b,hfb,hgb⟩ := ((eMem x).1 hx).2
      have eb := (edge_functional h hf).2.2 x b y hfb hay
      exact ⟨x,hxa,eb ▸ hgb⟩
    · rintro ⟨a,hxa,hay⟩
      obtain ⟨hx,ea⟩ := (ee x a).1 hxa
      subst a
      obtain ⟨b,hfb,hgb⟩ := ((eMem x).1 hx).2
      have eb := (edge_functional h hg).2.2 x b y hgb hay
      exact ⟨x,hxa,eb ▸ hfb⟩
  · intro X k hk hc
    have rangeE : ∀ x a, N.edge k x a → N.mem a E := by
      intro x a ha
      obtain ⟨b,hb⟩ := (edge_functional h hf).2.1 a (edge_typed h hk ha).2
      obtain ⟨a',ha',hb'⟩ := (hc x b).1 ⟨a,ha,hb⟩
      have ea := (edge_functional h hk).2.2 x a' a ha' ha
      exact (eMem a).2 ⟨(edge_typed h hk ha).2,b,hb,ea ▸ hb'⟩
    obtain ⟨u,hu,hue⟩ := restrict_codomain h hk eObj rangeE
    have hfac : N.compEquals e u k := by
      intro x a
      constructor
      · intro ha
        exact ⟨a,(hue x a).2 ha,(ee a a).2 ⟨rangeE x a ha,rfl⟩⟩
      · rintro ⟨a',ha',haa⟩
        have ea := ((ee a' a).1 haa).2
        exact ea ▸ (hue x a').1 ha'
    refine ⟨u,⟨hu,hfac⟩,?_⟩
    intro u' hu'
    apply morphism_pointwise h hu'.1 hu
    intro x a b ha hb
    have haE := (edge_typed h hu'.1 ha).2
    have hka := (hu'.2 x a).2 ⟨a,ha,(ee a a).2 ⟨haE,rfl⟩⟩
    exact (edge_functional h hk).2.2 x a b hka ((hue x b).1 hb)

def InjectiveEdges (N : Expansion U) (m : U) : Prop :=
  ∀ x y a, N.edge m x a → N.edge m y a → x = y

include h in
theorem monic_of_injective {B A m : U} (hm : N.morphism B A m)
    (hi : N.InjectiveEdges m) : N.monic B A m := by
  refine ⟨hm,?_⟩
  intro X f g hf hg hc
  apply morphism_pointwise h hf hg
  intro x b c hb hc'
  obtain ⟨a,ha⟩ := (edge_functional h hm).2.1 b (edge_typed h hf hb).2
  obtain ⟨c',hc'',ha'⟩ := (hc x a).1 ⟨b,hb,ha⟩
  have ec := (edge_functional h hg).2.2 x c' c hc'' hc'
  exact hi b c a ha (ec ▸ ha')

include h in
theorem injective_of_monic {B A m : U} (hm : N.monic B A m) : N.InjectiveEdges m := by
  intro b c a hb hc
  obtain ⟨o,ho,_⟩ := empty_object h
  obtain ⟨T,hT,ht⟩ := singleton_object h o (h.f3 o ho.1)
  obtain ⟨f,hf,fe⟩ := constant_morphism h T B b hT hm.1.1 (edge_typed h hm.1 hb).1
  obtain ⟨g,hg,ge⟩ := constant_morphism h T B c hT hm.1.1 (edge_typed h hm.1 hc).1
  have hcomm : N.commutes m f m g := by
    intro x z
    constructor
    · rintro ⟨b',hb',hz⟩
      obtain ⟨hx,eb⟩ := (fe x b').1 hb'
      subst b'
      have ez := (edge_functional h hm.1).2.2 b z a hz hb
      exact ⟨c,(ge x c).2 ⟨hx,rfl⟩,ez.symm ▸ hc⟩
    · rintro ⟨c',hc',hz⟩
      obtain ⟨hx,ec⟩ := (ge x c').1 hc'
      subst c'
      have ez := (edge_functional h hm.1).2.2 c z a hz hc
      exact ⟨b,(fe x b).2 ⟨hx,rfl⟩,ez.symm ▸ hb⟩
  have e := hm.2 T f g hf hg hcomm
  have hfb := (fe o b).2 ⟨(ht o).2 rfl,rfl⟩
  rw [e] at hfb
  exact ((ge o b).1 hfb).2

include h in
theorem raw_inverse_image {X A B f m : U} (hf : N.morphism X A f) (hm : N.morphism B A m) :
    ∃ r, N.Raw r (fun x b => ∃ a, N.edge f x a ∧ N.edge m b a) := by
  obtain ⟨rf,hrf⟩ := raw_of_morphism h hf
  obtain ⟨rm,hrm⟩ := raw_of_morphism h hm
  obtain ⟨r,hr,he⟩ := Instances.inverse_image_instance h rf rm
  refine ⟨r,hr,?_⟩
  intro z
  constructor
  · intro hz
    obtain ⟨x,b,a,hf',hm',e⟩ := (he z).1 hz
    exact ⟨x,b,⟨a,(raw_edge h hrf x a).1 hf',(raw_edge h hrm b a).1 hm'⟩,e⟩
  · rintro ⟨x,b,⟨a,hf',hm'⟩,e⟩
    exact (he z).2 ⟨x,b,a,(raw_edge h hrf x a).2 hf',(raw_edge h hrm b a).2 hm',e⟩

include h in
theorem factor_monic_image {X A B f m : U} (hf : N.morphism X A f) (hm : N.monic B A m)
    (hrange : ∀ x a, N.edge f x a → ∃ b, N.edge m b a) :
    UniqueWitness (fun g => N.morphism X B g ∧ N.compEquals m g f) := by
  obtain ⟨r,hr⟩ := raw_inverse_image h hf hm.1
  have hi := injective_of_monic h hm
  have hfun : N.Functional X B (fun x b => ∃ a, N.edge f x a ∧ N.edge m b a) := by
    refine ⟨?_,?_,?_⟩
    · rintro x b ⟨a,ha,hb⟩
      exact ⟨(edge_typed h hf ha).1,(edge_typed h hm.1 hb).1⟩
    · intro x hx
      obtain ⟨a,ha⟩ := (edge_functional h hf).2.1 x hx
      obtain ⟨b,hb⟩ := hrange x a ha
      exact ⟨b,a,ha,hb⟩
    · rintro x b c ⟨a,ha,hb⟩ ⟨a',ha',hc⟩
      have e := (edge_functional h hf).2.2 x a' a ha' ha
      exact hi b c a hb (e ▸ hc)
  obtain ⟨g,hg,he⟩ := morphism_of_raw h hf.1 hm.1.1 hr hfun
  have hfac : N.compEquals m g f := by
    intro x a
    constructor
    · intro ha
      obtain ⟨b,hb⟩ := hrange x a ha
      exact ⟨b,(he x b).2 ⟨a,ha,hb⟩,hb⟩
    · rintro ⟨b,hb,ha⟩
      obtain ⟨a',ha',hm'⟩ := (he x b).1 hb
      exact ((edge_functional h hm.1).2.2 b a' a hm' ha) ▸ ha'
  refine ⟨g,⟨hg,hfac⟩,?_⟩
  intro g' hg'
  apply hm.2 X g' g hg'.1 hg
  intro x a
  exact (hg'.2 x a).symm.trans (hfac x a)
end Expansion
end NFUTopos
