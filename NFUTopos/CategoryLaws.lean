import NFUTopos.GraphCalculus
namespace NFUTopos
universe u
namespace Expansion
variable {U : Type u} {N : Expansion U} (h : N.Axioms)

include h in
/-- Identity and associativity are equalities of the actual NFU graph sets. -/
theorem left_identity {A B f i k : U} (hf : N.morphism A B f)
    (hi : N.identityGraph B i) (hk : N.morphism A B k) (hc : N.compEquals i f k) : k = f := by
  apply morphism_ext h hk hf
  intro a b
  rw [hc a b]
  constructor
  · rintro ⟨c,hfc,hic⟩
    exact ((hi.2 c b).1 hic).2 ▸ hfc
  · intro hfb
    exact ⟨b,hfb,(hi.2 b b).2 ⟨(edge_typed h hf hfb).2,rfl⟩⟩

include h in
theorem right_identity {A B f i k : U} (hf : N.morphism A B f)
    (hi : N.identityGraph A i) (hk : N.morphism A B k) (hc : N.compEquals f i k) : k = f := by
  apply morphism_ext h hk hf
  intro a b
  rw [hc a b]
  constructor
  · rintro ⟨c,hic,hfc⟩
    exact ((hi.2 a c).1 hic).2.symm ▸ hfc
  · intro hfb
    exact ⟨a,(hi.2 a a).2 ⟨(edge_typed h hf hfb).1,rfl⟩,hfb⟩

include h in
theorem associative {A D f g k gf kg x y : U}
    (hx : N.morphism A D x) (hy : N.morphism A D y)
    (hgf : N.compEquals g f gf) (hkg : N.compEquals k g kg)
    (hleft : N.compEquals k gf x) (hright : N.compEquals kg f y) : x = y := by
  apply morphism_ext h hx hy
  intro a d
  rw [hleft a d,hright a d]
  constructor
  · rintro ⟨c,hac,hcd⟩
    obtain ⟨b,hab,hbc⟩ := (hgf a c).1 hac
    exact ⟨b,hab,(hkg b d).2 ⟨c,hbc,hcd⟩⟩
  · rintro ⟨b,hab,hbd⟩
    obtain ⟨c,hbc,hcd⟩ := (hkg b d).1 hbd
    exact ⟨c,(hgf a c).2 ⟨b,hab,hbc⟩,hcd⟩

theorem arrow_from_terminal_monic {T A f : U} (hT : N.terminal T)
    (hf : N.morphism T A f) : N.monic T A f := by
  refine ⟨hf,?_⟩
  intro X g k hg hk _
  obtain ⟨u,_,hu⟩ := hT.2 X hg.1
  exact (hu g hg).trans (hu k hk).symm
end Expansion
end NFUTopos
