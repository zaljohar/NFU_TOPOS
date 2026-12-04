import NFUTopos.ComprehensionInstances

namespace NFUTopos
universe u
namespace Expansion
variable {U : Type u} {N : Expansion U}

/-- Exact ordinary graph of a relation. This is a metatheoretic predicate;
    existence is established by explicit comprehension instances, not assumed. -/
def Raw (N : Expansion U) (g : U) (R : U → U → Prop) : Prop :=
  N.isSet g ∧ ∀ z, N.mem z g ↔ ∃ a b, R a b ∧ z = N.pair a b

def Functional (N : Expansion U) (A B : U) (R : U → U → Prop) : Prop :=
  (∀ a b, R a b → N.mem a A ∧ N.mem b B) ∧
  (∀ a, N.mem a A → ∃ b, R a b) ∧
  (∀ a b c, R a b → R a c → b = c)

variable (h : N.Axioms)

include h in
theorem raw_edge {g : U} {R : U → U → Prop} (hr : N.Raw g R) (a b : U) :
    N.mem (N.pair a b) g ↔ R a b := by
  constructor
  · intro hm
    obtain ⟨x,y,hR,he⟩ := (hr.2 _).1 hm
    obtain ⟨ha,hb⟩ := h.base.pair_injective _ _ _ _ he
    simpa only [ha,hb] using hR
  · intro hm
    exact (hr.2 _).2 ⟨a,b,hm,rfl⟩

include h in
theorem lf_raw (A : U) (ha : N.object A) :
    ∃ g, N.Raw g (fun x y => N.mem x A ∧ N.F x y) := by
  obtain ⟨g,hg,hm⟩ := h.lf A ha
  refine ⟨g,hg,fun z => ⟨?_, ?_⟩⟩
  · intro hz
    obtain ⟨x,y,hx,hxy,he⟩ := (hm z).1 hz
    exact ⟨x,y,⟨hx,hxy⟩,he⟩
  · rintro ⟨x,y,⟨hx,hxy⟩,he⟩
    exact (hm z).2 ⟨x,y,hx,hxy,he⟩

include h in
theorem edge_functional {A B g : U} (hg : N.morphism A B g) :
    N.Functional A B (N.edge g) := by
  refine ⟨fun a b hab => edge_typed h hg hab, ?_, ?_⟩
  · intro a ha
    obtain ⟨b,_,hb,_⟩ := hg.2.2.2.2 a ha
    exact ⟨b,hb⟩
  · intro a b c hb hc
    obtain ⟨d,_,hd,hu⟩ := hg.2.2.2.2 a (edge_typed h hg hb).1
    exact (hu b (edge_typed h hg hb).2 hb).trans (hu c (edge_typed h hg hc).2 hc).symm

include h in
theorem raw_of_morphism {A B g : U} (hg : N.morphism A B g) :
    ∃ r, N.Raw r (N.edge g) := by
  obtain ⟨lA,hA⟩ := lf_raw h A hg.1
  obtain ⟨lB,hB⟩ := lf_raw h B hg.2.1
  obtain ⟨r,hr,hm⟩ := Instances.decode_instance h g lA lB
  refine ⟨r,hr,?_⟩
  intro z
  constructor
  · intro hz
    obtain ⟨a,b,u,w,hg',ha,hb,he⟩ := (hm z).1 hz
    exact ⟨a,b,⟨u,w,((raw_edge h hA a u).1 ha).2,
      ((raw_edge h hB b w).1 hb).2,hg'⟩,he⟩
  · rintro ⟨a,b,hedge,he⟩
    obtain ⟨ha,hb⟩ := edge_typed h hg hedge
    obtain ⟨u,w,hu,hw,hg'⟩ := hedge
    exact (hm z).2 ⟨a,b,u,w,hg',(raw_edge h hA a u).2 ⟨ha,hu⟩,
      (raw_edge h hB b w).2 ⟨hb,hw⟩,he⟩

include h in
theorem morphism_of_raw {A B r : U} {R : U → U → Prop}
    (hA : N.object A) (hB : N.object B) (hr : N.Raw r R)
    (hf : N.Functional A B R) :
    ∃ g, N.morphism A B g ∧ ∀ a b, N.edge g a b ↔ R a b := by
  obtain ⟨lA,hlA⟩ := lf_raw h A hA
  obtain ⟨lB,hlB⟩ := lf_raw h B hB
  obtain ⟨g,hg,hm⟩ := Instances.encode_instance h r lA lB
  have he : ∀ a b, N.edge g a b ↔ R a b := by
    intro a b
    constructor
    · rintro ⟨u,w,hu,hw,hp⟩
      obtain ⟨a',b',u',w',hr',h1,h2,heq⟩ := (hm _).1 hp
      obtain ⟨eu,ew⟩ := h.base.pair_injective _ _ _ _ heq
      have hu' := ((raw_edge h hlA a' u').1 h1).2
      have hw' := ((raw_edge h hlB b' w').1 h2).2
      have ea := (h.f1 _ _ _ _ hu hu').2 eu
      have eb := (h.f1 _ _ _ _ hw hw').2 ew
      have hh := (raw_edge h hr a' b').1 hr'
      simpa only [ea,eb] using hh
    · intro hab
      obtain ⟨ha,hb⟩ := hf.1 a b hab
      obtain ⟨u,hu⟩ := hA.2 a ha
      obtain ⟨w,hw⟩ := hB.2 b hb
      exact ⟨u,w,hu,hw,(hm _).2 ⟨a,b,u,w,(raw_edge h hr a b).2 hab,
        (raw_edge h hlA a u).2 ⟨ha,hu⟩,(raw_edge h hlB b w).2 ⟨hb,hw⟩,rfl⟩⟩
  refine ⟨g,⟨hA,hB,hg,?_,?_⟩,he⟩
  · intro z hz
    obtain ⟨a,b,u,w,_,ha,hb,heq⟩ := (hm z).1 hz
    obtain ⟨ha',hu⟩ := (raw_edge h hlA a u).1 ha
    obtain ⟨hb',hw⟩ := (raw_edge h hlB b w).1 hb
    exact ⟨a,b,u,w,ha',hb',hu,hw,heq⟩
  · intro a ha
    obtain ⟨b,hab⟩ := hf.2.1 a ha
    exact ⟨b,(hf.1 a b hab).2,(he a b).2 hab,
      fun b' _ hb' => hf.2.2 a b' b ((he a b').1 hb') hab⟩

theorem raw_congr {r : U} {R S : U → U → Prop} (hr : N.Raw r R)
    (he : ∀ a b, R a b ↔ S a b) : N.Raw r S := by
  refine ⟨hr.1,?_⟩
  intro z
  constructor
  · intro hz
    obtain ⟨a,b,hab,e⟩ := (hr.2 z).1 hz
    exact ⟨a,b,(he a b).1 hab,e⟩
  · rintro ⟨a,b,hab,e⟩
    exact (hr.2 z).2 ⟨a,b,(he a b).2 hab,e⟩

include h in
theorem raw_id (A : U) : ∃ r, N.Raw r (fun a b => N.mem a A ∧ a = b) := by
  obtain ⟨r,hr,hm⟩ := Instances.id_instance h A
  refine ⟨r,hr,?_⟩
  intro z
  constructor
  · intro hz
    obtain ⟨a,ha,e⟩ := (hm z).1 hz
    exact ⟨a,a,⟨ha,rfl⟩,e⟩
  · rintro ⟨a,b,⟨ha,e⟩,he⟩
    subst b
    exact (hm z).2 ⟨a,ha,he⟩

include h in
theorem inclusion (A B : U) (hA : N.object A) (hB : N.object B)
    (hs : ∀ a, N.mem a A → N.mem a B) :
    ∃ g, N.morphism A B g ∧ ∀ a b, N.edge g a b ↔ N.mem a A ∧ a = b := by
  obtain ⟨r,hr⟩ := raw_id h A
  apply morphism_of_raw h hA hB hr
  refine ⟨?_,?_,?_⟩
  · rintro a b ⟨ha,e⟩
    exact ⟨ha,e ▸ hs a ha⟩
  · intro a ha
    exact ⟨a,ha,rfl⟩
  · rintro a b c ⟨_,hb⟩ ⟨_,hc⟩
    exact hb.symm.trans hc

include h in
theorem identity_exists (A : U) (hA : N.object A) : UniqueWitness (N.identityGraph A) := by
  obtain ⟨g,hg,he⟩ := inclusion h A A hA hA (fun _ ha => ha)
  exact ⟨g,⟨hg,he⟩,fun y hy => morphism_ext h hy.1 hg (fun a b => (hy.2 a b).trans (he a b).symm)⟩

include h in
theorem raw_composition {A B C f g : U} (hf : N.morphism A B f) (hg : N.morphism B C g) :
    ∃ r, N.Raw r (N.compositeEdge g f) := by
  obtain ⟨rf,hrf⟩ := raw_of_morphism h hf
  obtain ⟨rg,hrg⟩ := raw_of_morphism h hg
  obtain ⟨r,hr,hm⟩ := Instances.comp_instance h rf rg
  refine ⟨r,hr,?_⟩
  intro z
  constructor
  · intro hz
    obtain ⟨a,b,c,hab,hbc,he⟩ := (hm z).1 hz
    exact ⟨a,c,⟨b,(raw_edge h hrf a b).1 hab,(raw_edge h hrg b c).1 hbc⟩,he⟩
  · rintro ⟨a,c,⟨b,hab,hbc⟩,he⟩
    exact (hm z).2 ⟨a,b,c,(raw_edge h hrf a b).2 hab,(raw_edge h hrg b c).2 hbc,he⟩

include h in
theorem composition_exists {A B C f g : U} (hf : N.morphism A B f) (hg : N.morphism B C g) :
    UniqueWitness (fun k => N.morphism A C k ∧ N.compEquals g f k) := by
  obtain ⟨r,hr⟩ := raw_composition h hf hg
  have ff := edge_functional h hf
  have fg := edge_functional h hg
  have func : N.Functional A C (N.compositeEdge g f) := by
    refine ⟨?_,?_,?_⟩
    · rintro a c ⟨b,hab,hbc⟩
      exact ⟨(ff.1 a b hab).1,(fg.1 b c hbc).2⟩
    · intro a ha
      obtain ⟨b,hab⟩ := ff.2.1 a ha
      obtain ⟨c,hbc⟩ := fg.2.1 b (ff.1 a b hab).2
      exact ⟨c,b,hab,hbc⟩
    · rintro a c d ⟨b,hab,hbc⟩ ⟨b',hab',hb'd⟩
      have e := ff.2.2 a b b' hab hab'
      subst b'
      exact fg.2.2 b c d hbc hb'd
  obtain ⟨k,hk,he⟩ := morphism_of_raw h hf.1 hg.2.1 hr func
  exact ⟨k,⟨hk,he⟩,fun y hy => morphism_ext h hy.1 hk (fun a b => (hy.2 a b).trans (he a b).symm)⟩

theorem category_operations (h : N.Axioms) : N.categoryOperations :=
  ⟨identity_exists h,fun _ _ _ _ _ hf hg => composition_exists h hf hg⟩

include h in
theorem constant_morphism (A B c : U) (hA : N.object A) (hB : N.object B) (hc : N.mem c B) :
    ∃ g, N.morphism A B g ∧ ∀ a b, N.edge g a b ↔ N.mem a A ∧ b = c := by
  obtain ⟨r,hr,hm⟩ := Instances.constant_instance h A c
  have hraw : N.Raw r (fun a b => N.mem a A ∧ b = c) := by
    refine ⟨hr,?_⟩
    intro z
    constructor
    · intro hz
      obtain ⟨a,ha,he⟩ := (hm z).1 hz
      exact ⟨a,c,⟨ha,rfl⟩,he⟩
    · rintro ⟨a,b,⟨ha,he⟩,e⟩
      subst b
      exact (hm z).2 ⟨a,ha,e⟩
  apply morphism_of_raw h hA hB hraw
  refine ⟨?_,?_,?_⟩
  · rintro a b ⟨ha,he⟩
    exact ⟨ha,he.symm ▸ hc⟩
  · intro a ha
    exact ⟨c,ha,rfl⟩
  · rintro a b b' ⟨_,he⟩ ⟨_,he'⟩
    exact he.trans he'.symm

include h in
theorem empty_object : ∃ O, N.object O ∧ ∀ x, ¬ N.mem x O := by
  obtain ⟨O,hO,he⟩ := Instances.empty_instance h
  have hn : ∀ x, ¬ N.mem x O := fun x hx => (he x).1 hx rfl
  exact ⟨O,⟨hO,fun x hx => False.elim (hn x hx)⟩,hn⟩

include h in
theorem singleton_object (a : U) (ha : N.domain a) :
    ∃ T, N.object T ∧ ∀ x, N.mem x T ↔ x = a := by
  obtain ⟨T,hT,he⟩ := Instances.singleton_instance h a
  refine ⟨T,⟨hT,?_⟩,he⟩
  intro x hx
  have e := (he x).1 hx
  exact e.symm ▸ ha

include h in
theorem initial_of_empty {O : U} (hO : N.object O) (he : ∀ x, ¬ N.mem x O) : N.initial O := by
  refine ⟨hO,?_⟩
  intro X hX
  have hg : N.morphism O X O := by
    exact ⟨hO,hX,hO.1,fun z hz => False.elim (he z hz),fun a ha => False.elim (he a ha)⟩
  refine ⟨O,hg,?_⟩
  intro g hg'
  apply morphism_ext h hg' hg
  intro a b
  exact ⟨fun hh => False.elim (he a (edge_typed h hg' hh).1),
    fun hh => False.elim (he a (edge_typed h hg hh).1)⟩

include h in
theorem terminal_of_singleton {T c : U} (hT : N.object T) (he : ∀ x, N.mem x T ↔ x = c) :
    N.terminal T := by
  refine ⟨hT,?_⟩
  intro X hX
  obtain ⟨g,hg,hge⟩ := constant_morphism h X T c hX hT ((he c).2 rfl)
  refine ⟨g,hg,?_⟩
  intro f hf
  apply morphism_ext h hf hg
  intro a b
  rw [hge a b]
  constructor
  · intro hab
    obtain ⟨ha,hb⟩ := edge_typed h hf hab
    exact ⟨ha,(he b).1 hb⟩
  · rintro ⟨ha,hb⟩
    obtain ⟨d,hd,had,_⟩ := hf.2.2.2.2 a ha
    have ed := (he d).1 hd
    rw [hb,←ed]
    exact had

theorem nondegenerate (h : N.Axioms) : N.Nondegenerate := by
  obtain ⟨O,hO,he⟩ := empty_object h
  obtain ⟨T,hT,ht⟩ := singleton_object h O (h.f3 O hO.1)
  refine ⟨O,T,initial_of_empty h hO he,terminal_of_singleton h hT ht,?_⟩
  rintro ⟨f,hf⟩
  obtain ⟨b,hb,_,_⟩ := hf.2.2.2.2 O ((ht O).2 rfl)
  exact he b hb

end Expansion
end NFUTopos
