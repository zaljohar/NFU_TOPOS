import NFUTopos.ETCSBridge
import NFUTopos.GraphCalculus

namespace NFUTopos.ETCSBridge
universe u
variable {U : Type u} {N : Expansion U} (h : N.Axioms)

theorem coded_iff {a b g : U} (ha : N.object a) (hb : N.object b) :
    (theory h).FMapOn a b g ↔ N.morphism a b g := by
  constructor
  · rintro ⟨hs,hmem,ht,hu⟩
    refine ⟨ha,hb,hs,?_,?_⟩
    · intro z hz
      obtain ⟨x,y,p,q,he,hx,hy,hp,hq⟩ := hmem z hz
      exact ⟨x,y,p,q,hx,hy,hp,hq,he⟩
    · intro x hx
      obtain ⟨y,p,q,hy,hp,hq,he⟩ := ht x hx
      refine ⟨y,hy,⟨p,q,hp,hq,he⟩,?_⟩
      rintro y' hy' ⟨p',q',hp',hq',he'⟩
      exact (hu x y y' p q p' q' hx hy hy' hp hq hp' hq' he he').symm
  · intro hg
    refine ⟨hg.2.2.1,?_,?_,?_⟩
    · intro z hz
      obtain ⟨x,y,p,q,hx,hy,hp,hq,he⟩ := hg.2.2.2.1 z hz
      exact ⟨x,y,p,q,he,hx,hy,hp,hq⟩
    · intro x hx
      obtain ⟨y,hy,⟨p,q,hp,hq,he⟩,_⟩ := hg.2.2.2.2 x hx
      exact ⟨y,p,q,hy,hp,hq,he⟩
    · intro x y y' p q p' q' hx hy hy' hp hq hp' hq' he he'
      obtain ⟨z,_,_,hu⟩ := hg.2.2.2.2 x hx
      exact (hu y hy ⟨p,q,hp,hq,he⟩).trans (hu y' hy' ⟨p',q',hp',hq',he'⟩).symm

theorem corresponds_iff {a b g r : U} (hg : N.morphism a b g) :
    (theory h).Corresponds a b g r ↔
      ∀ x y, (theory h).Edge r x y ↔ N.edge g x y := by
  constructor
  · intro he x y
    exact (he x y).trans ⟨fun h' => h'.2.2, fun h' =>
      ⟨(N.edge_typed h hg h').1,(N.edge_typed h hg h').2,h'⟩⟩
  · intro he x y
    exact (he x y).trans ⟨fun h' => ⟨(N.edge_typed h hg h').1,
      (N.edge_typed h hg h').2,h'⟩,fun h' => h'.2.2⟩

/-- The original coded morphisms and the ETCS graph morphisms have the same
typed edges. Identity and composition therefore use the same edge equations. -/
def GraphAgreement : Prop :=
  (∀ a b r, N.object a → N.object b → (theory h).MapOn a b r →
    UniqueWitness (fun g => N.morphism a b g ∧ ∀ x y, (theory h).Edge r x y ↔ N.edge g x y)) ∧
  (∀ a b g, N.morphism a b g →
    UniqueWitness (fun r => (theory h).MapOn a b r ∧ ∀ x y, (theory h).Edge r x y ↔ N.edge g x y))

theorem graph_agreement : GraphAgreement h := by
  constructor
  · intro a b r ha hb hr
    obtain ⟨g,hg,he,hu⟩ := (theory h).unique_encoding ha hb hr
    have hm := (coded_iff h ha hb).mp hg
    refine ⟨g,⟨hm,(corresponds_iff h hm).mp he⟩,?_⟩
    intro k hk
    exact hu k ((coded_iff h ha hb).mpr hk.1) ((corresponds_iff h hk.1).mpr hk.2)
  · intro a b g hg
    obtain ⟨r,hr,he,hu⟩ := (theory h).unique_decoding hg.1 hg.2.1
      ((coded_iff h hg.1 hg.2.1).mpr hg)
    exact ⟨r,⟨hr,(corresponds_iff h hg).mp he⟩,fun k hk =>
      hu k hk.1 ((corresponds_iff h hg).mpr hk.2)⟩

end NFUTopos.ETCSBridge
