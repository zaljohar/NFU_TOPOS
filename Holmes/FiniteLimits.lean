import Holmes.Category

namespace Holmes.Recovered
universe u
variable {U : Type u} (M : Recovered U)

/-- Products are specified by actual graph projections and the ordinary
universal property. -/
def Product (a b p : U) : Prop :=
  ∃ l : M.Hom p a, ∃ r : M.Hom p b,
    ∀ c (f : M.Hom c a) (g : M.Hom c b),
      ∃ h : M.Hom c p, M.comp h l = f ∧ M.comp h r = g ∧
        ∀ k : M.Hom c p, M.comp k l = f → M.comp k r = g → k = h

theorem projections_exist (a b : U) :
    ∃ l : M.Hom (M.prod a b) a, ∃ r : M.Hom (M.prod a b) b,
    (∀ z x, M.Edge l.code z x ↔ M.E x a ∧ ∃ y, M.E y b ∧ z = M.pair x y) ∧
    (∀ z y, M.Edge r.code z y ↔ M.E y b ∧ ∃ x, M.E x a ∧ z = M.pair x y) := by
  let φ : Formula U := .ex 3 (.and (.mem (v 3) (k b)) (.eq (v 1) (pairT (v 2) (v 3))))
  let ψ : Formula U := .ex 3 (.and (.mem (v 3) (k a)) (.eq (v 1) (pairT (v 3) (v 2))))
  obtain ⟨l,hl⟩ := M.graph (M.prod a b) a φ (fun z x => ∃ y, M.E y b ∧ z = M.pair x y) (by
    intro ρ; simp [φ,Formula.eval,Term.eval,put])
  obtain ⟨r,hr⟩ := M.graph (M.prod a b) b ψ (fun z y => ∃ x, M.E x a ∧ z = M.pair x y) (by
    intro ρ; simp [ψ,Formula.eval,Term.eval,put])
  have hL : M.MapOn (M.prod a b) a l := M.map_of_spec hl (by
    intro z hz
    obtain ⟨x,y,hx,hy,rfl⟩ := (M.prod_spec a b z).1 hz
    exact ⟨x,hx,y,hy,rfl⟩) (by
    rintro z x x' _ _ _ ⟨y,_,he⟩ ⟨y',_,he'⟩
    exact (M.pair_inj (he.symm.trans he')).1)
  have hR : M.MapOn (M.prod a b) b r := M.map_of_spec hr (by
    intro z hz
    obtain ⟨x,y,hx,hy,rfl⟩ := (M.prod_spec a b z).1 hz
    exact ⟨y,hy,x,hx,rfl⟩) (by
    rintro z y y' _ _ _ ⟨x,_,he⟩ ⟨x',_,he'⟩
    exact (M.pair_inj (he.symm.trans he')).2)
  refine ⟨⟨l,hL⟩,⟨r,hR⟩,?_,?_⟩
  · intro z x; rw [M.edge_spec hl]; constructor
    · rintro ⟨_,hx,h⟩; exact ⟨hx,h⟩
    · rintro ⟨hx,y,hy,rfl⟩; exact ⟨(M.mem_prod _ _ _ _).2 ⟨hx,hy⟩,hx,y,hy,rfl⟩
  · intro z y; rw [M.edge_spec hr]; constructor
    · rintro ⟨_,hy,h⟩; exact ⟨hy,h⟩
    · rintro ⟨hy,x,hx,rfl⟩; exact ⟨(M.mem_prod _ _ _ _).2 ⟨hx,hy⟩,hy,x,hx,rfl⟩

theorem pairing_exists {a b c : U} (f : M.Hom c a) (g : M.Hom c b) :
    ∃ h : M.Hom c (M.prod a b), ∀ z w, M.Edge h.code z w ↔
      ∃ x y, M.Edge f.code z x ∧ M.Edge g.code z y ∧ w = M.pair x y := by
  let φ : Formula U := .ex 3 (.ex 4 (.and (edgeF f.code (v 1) (v 3))
    (.and (edgeF g.code (v 1) (v 4)) (.eq (v 2) (pairT (v 3) (v 4))))))
  obtain ⟨r,hr⟩ := M.graph c (M.prod a b) φ
    (fun z w => ∃ x y, M.Edge f.code z x ∧ M.Edge g.code z y ∧ w = M.pair x y) (by
      intro ρ; simp [φ,Formula.eval,Term.eval,Edge,put])
  refine ⟨⟨r,M.map_of_spec hr ?_ ?_⟩,?_⟩
  · intro z hz
    obtain ⟨x,hx,hzx⟩ := f.valid.total z hz
    obtain ⟨y,hy,hzy⟩ := g.valid.total z hz
    exact ⟨M.pair x y,(M.mem_prod _ _ _ _).2 ⟨hx,hy⟩,x,y,hzx,hzy,rfl⟩
  · rintro z w w' _ _ _ ⟨x,y,hx,hy,rfl⟩ ⟨x',y',hx',hy',rfl⟩
    rw [f.valid.single z x x' hx hx',g.valid.single z y y' hy hy']
  · intro z w; rw [M.edge_spec hr]; constructor
    · exact fun h => h.2.2
    · rintro ⟨x,y,hx,hy,rfl⟩
      exact ⟨(M.bounds f.valid hx).1,(M.mem_prod _ _ _ _).2 ⟨(M.bounds f.valid hx).2,(M.bounds g.valid hy).2⟩,x,y,hx,hy,rfl⟩

theorem product_universal (a b : U) : M.Product a b (M.prod a b) := by
  obtain ⟨l,r,hl,hr⟩ := M.projections_exist a b
  refine ⟨l,r,?_⟩
  intro c f g
  obtain ⟨h,hh⟩ := M.pairing_exists f g
  refine ⟨h,?_,?_,?_⟩
  · apply Hom.ext; intro z x; rw [M.comp_edge]
    constructor
    · rintro ⟨w,hw,he⟩
      obtain ⟨i,j,hi,hj,rfl⟩ := (hh z w).1 hw
      obtain ⟨_,y,_,hp⟩ := (hl _ x).1 he
      have hi' := (M.pair_inj hp).1
      subst i; exact hi
    · intro hx
      obtain ⟨y,hy,he⟩ := g.valid.total z (M.bounds f.valid hx).1
      exact ⟨M.pair x y,(hh _ _).2 ⟨x,y,hx,he,rfl⟩,(hl _ _).2 ⟨(M.bounds f.valid hx).2,y,hy,rfl⟩⟩
  · apply Hom.ext; intro z y; rw [M.comp_edge]
    constructor
    · rintro ⟨w,hw,he⟩
      obtain ⟨i,j,hi,hj,rfl⟩ := (hh z w).1 hw
      obtain ⟨_,x,_,hp⟩ := (hr _ y).1 he
      have hj' := (M.pair_inj hp).2
      subst j; exact hj
    · intro hy
      obtain ⟨x,hx,he⟩ := f.valid.total z (M.bounds g.valid hy).1
      exact ⟨M.pair x y,(hh _ _).2 ⟨x,y,he,hy,rfl⟩,(hr _ _).2 ⟨(M.bounds g.valid hy).2,x,hx,rfl⟩⟩
  · intro k hkL hkR
    apply Hom.ext; intro z w
    constructor
    · intro hw
      obtain ⟨x,y,hx,hy,rfl⟩ := (M.prod_spec a b w).1 (M.bounds k.valid hw).2
      have hfx : M.Edge f.code z x := by
        rw [← hkL,M.comp_edge]
        exact ⟨M.pair x y,hw,(hl _ _).2 ⟨hx,y,hy,rfl⟩⟩
      have hgy : M.Edge g.code z y := by
        rw [← hkR,M.comp_edge]
        exact ⟨M.pair x y,hw,(hr _ _).2 ⟨hy,x,hx,rfl⟩⟩
      exact (hh _ _).2 ⟨x,y,hfx,hgy,rfl⟩
    · intro hw
      obtain ⟨x,y,hx,hy,rfl⟩ := (hh z w).1 hw
      obtain ⟨q,hq,hk⟩ := k.valid.total z (M.bounds f.valid hx).1
      obtain ⟨i,j,hi,hj,rfl⟩ := (M.prod_spec a b q).1 hq
      have hi' : M.Edge f.code z i := by
        rw [← hkL,M.comp_edge]; exact ⟨_,hk,(hl _ _).2 ⟨hi,j,hj,rfl⟩⟩
      have hj' : M.Edge g.code z j := by
        rw [← hkR,M.comp_edge]; exact ⟨_,hk,(hr _ _).2 ⟨hj,i,hi,rfl⟩⟩
      have ex := f.valid.single z x i hx hi'
      have ey := g.valid.single z y j hy hj'
      subst i; subst j; exact hk

def Equalizer {a b : U} (f g : M.Hom a b) : Prop :=
  ∃ e, ∃ i : M.Hom e a, M.comp i f = M.comp i g ∧
    ∀ c (h : M.Hom c a), M.comp h f = M.comp h g →
      ∃ k : M.Hom c e, M.comp k i = h ∧ ∀ l : M.Hom c e, M.comp l i = h → l = k

theorem equalizer_subset_exists {a b : U} (f g : M.Hom a b) :
    ∃ e, (∀ x, M.E x e → M.E x a) ∧ ∃ i : M.Hom e a,
      M.comp i f = M.comp i g ∧
        ∀ c (h : M.Hom c a), M.comp h f = M.comp h g →
          ∃ k : M.Hom c e, M.comp k i = h ∧ ∀ l : M.Hom c e, M.comp l i = h → l = k := by
  let φ : Formula U := .ex 1 (.and (edgeF f.code (v 0) (v 1)) (edgeF g.code (v 0) (v 1)))
  obtain ⟨e,he⟩ := M.separate a φ (fun x => ∃ y, M.Edge f.code x y ∧ M.Edge g.code x y) (by
    intro ρ; simp [φ,Formula.eval,Term.eval,Edge,put])
  obtain ⟨i,hi⟩ := M.graph e a (.eq (v 1) (v 2)) (fun x y => x = y) (by intro ρ; rfl)
  have hiMap : M.MapOn e a i := M.map_of_spec hi (fun x hx => ⟨x,((he x).1 hx).1,rfl⟩) (by
    intro x y z _ _ _ h k; exact h.symm.trans k)
  let I : M.Hom e a := ⟨i,hiMap⟩
  have iEdge : ∀ x y, M.Edge I.code x y ↔ M.E x e ∧ x = y := by
    intro x y; change M.Edge i x y ↔ _; rw [M.edge_spec hi]
    constructor
    · rintro ⟨hx,_,h⟩; exact ⟨hx,h⟩
    · rintro ⟨hx,rfl⟩; exact ⟨hx,((he x).1 hx).1,rfl⟩
  refine ⟨e,fun x hx => ((he x).1 hx).1,I,?_,?_⟩
  · apply Hom.ext; intro x y; simp only [M.comp_edge,iEdge]
    constructor
    · rintro ⟨z,⟨hx,rfl⟩,hf⟩
      obtain ⟨q,hfq,hgq⟩ := ((he x).1 hx).2
      have h := f.valid.single x y q hf hfq
      subst q; exact ⟨x,⟨hx,rfl⟩,hgq⟩
    · rintro ⟨z,⟨hx,rfl⟩,hg⟩
      obtain ⟨q,hfq,hgq⟩ := ((he x).1 hx).2
      have h := g.valid.single x y q hg hgq
      subst q; exact ⟨x,⟨hx,rfl⟩,hfq⟩
  · intro c h hh
    have inside : ∀ x y, M.Edge h.code x y → M.E y e := by
      intro x y hxy
      have hy := (M.bounds h.valid hxy).2
      obtain ⟨z,_,hyz⟩ := f.valid.total y hy
      have hz : M.Edge (M.comp h g).code x z := by
        rw [← hh,M.comp_edge]; exact ⟨y,hxy,hyz⟩
      obtain ⟨y',hxy',hy'z⟩ := (M.comp_edge h g x z).1 hz
      have eqy := h.valid.single x y y' hxy hxy'
      subst y'; exact (he y).2 ⟨hy,z,hyz,hy'z⟩
    obtain ⟨k,hk⟩ := M.graph c e (edgeF h.code (v 1) (v 2)) (M.Edge h.code) (by intro ρ; rfl)
    let K : M.Hom c e := ⟨k,M.map_of_spec hk (by
      intro x hx; obtain ⟨y,_,hxy⟩ := h.valid.total x hx; exact ⟨y,inside x y hxy,hxy⟩) (by
      intro x y z _ _ _ hy hz; exact h.valid.single x y z hy hz)⟩
    have kEdge : ∀ x y, M.Edge K.code x y ↔ M.Edge h.code x y := by
      intro x y; change M.Edge k x y ↔ _; rw [M.edge_spec hk]
      exact ⟨fun h => h.2.2,fun hxy => ⟨(M.bounds h.valid hxy).1,inside x y hxy,hxy⟩⟩
    refine ⟨K,?_,?_⟩
    · apply Hom.ext; intro x y; rw [M.comp_edge]
      constructor
      · rintro ⟨z,hz,hi⟩; obtain ⟨_,rfl⟩ := (iEdge z y).1 hi; exact (kEdge x z).1 hz
      · intro hxy; exact ⟨y,(kEdge x y).2 hxy,(iEdge y y).2 ⟨inside x y hxy,rfl⟩⟩
    · intro l hl; apply Hom.ext; intro x y; rw [kEdge,← hl,M.comp_edge]
      constructor
      · intro hxy; exact ⟨y,hxy,(iEdge y y).2 ⟨(M.bounds l.valid hxy).2,rfl⟩⟩
      · rintro ⟨z,hxz,hzy⟩; obtain ⟨_,rfl⟩ := (iEdge z y).1 hzy; exact hxz

theorem equalizer_exists {a b : U} (f g : M.Hom a b) : M.Equalizer f g := by
  obtain ⟨e,_,he⟩ := M.equalizer_subset_exists f g
  exact ⟨e,he⟩

end Holmes.Recovered
