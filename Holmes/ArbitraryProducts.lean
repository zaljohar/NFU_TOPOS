import Holmes.ETCS

/-! Categorical comparison needed by the independently encoded exponential:
its domain product is arbitrary, not just the canonical Bprod. All arrows
remain represented ambient graph codes. -/
namespace Holmes.Recovered
universe u
variable {U : Type u} (M : Recovered U)

theorem chosen_product_ext {a b c : U} (f g : M.Hom c (M.prod a b))
    (hl : M.comp f (M.leftProjection a b) = M.comp g (M.leftProjection a b))
    (hr : M.comp f (M.rightProjection a b) = M.comp g (M.rightProjection a b)) : f = g := by
  have ⟨left,right⟩ := Classical.choose_spec (Classical.choose_spec (M.projections_exist a b))
  have compare (f g : M.Hom c (M.prod a b))
      (hl : M.comp f (M.leftProjection a b) = M.comp g (M.leftProjection a b))
      (hr : M.comp f (M.rightProjection a b) = M.comp g (M.rightProjection a b))
      (z w : U) (he : M.Edge f.code z w) : M.Edge g.code z w := by
    obtain ⟨x,y,hx,hy,rfl⟩ := (M.prod_spec a b w).1 (M.bounds f.valid he).2
    obtain ⟨v,hv,hg⟩ := g.valid.total z (M.bounds f.valid he).1
    obtain ⟨x',y',hx',hy',rfl⟩ := (M.prod_spec a b v).1 hv
    have hleft : M.Edge (M.comp f (M.leftProjection a b)).code z x :=
      (M.comp_edge _ _ _ _).2 ⟨_,he,(left _ _).2 ⟨hx,y,hy,rfl⟩⟩
    rw [hl] at hleft
    have hleft' : M.Edge (M.comp g (M.leftProjection a b)).code z x' :=
      (M.comp_edge _ _ _ _).2 ⟨_,hg,(left _ _).2 ⟨hx',y',hy',rfl⟩⟩
    have hright : M.Edge (M.comp f (M.rightProjection a b)).code z y :=
      (M.comp_edge _ _ _ _).2 ⟨_,he,(right _ _).2 ⟨hy,x,hx,rfl⟩⟩
    rw [hr] at hright
    have hright' : M.Edge (M.comp g (M.rightProjection a b)).code z y' :=
      (M.comp_edge _ _ _ _).2 ⟨_,hg,(right _ _).2 ⟨hy',x',hx',rfl⟩⟩
    have ex := (M.comp g (M.leftProjection a b)).valid.single _ _ _ hleft hleft'
    have ey := (M.comp g (M.rightProjection a b)).valid.single _ _ _ hright hright'
    simpa only [ex,ey] using hg
  apply Hom.ext
  intro z w
  exact ⟨compare f g hl hr z w,compare g f hl.symm hr.symm z w⟩

end Holmes.Recovered

namespace Holmes.RankData
universe u
variable {U : Type u} (D : RankData U)

noncomputable def Bleft (a b : D.RankObj) : D.BHom (D.Bprod a b) a := D.toBHom (D.M.leftProjection a.val b.val)
noncomputable def Bright (a b : D.RankObj) : D.BHom (D.Bprod a b) b := D.toBHom (D.M.rightProjection a.val b.val)

def BProductCone {a b p : D.RankObj} (l : D.BHom p a) (r : D.BHom p b) : Prop :=
  ∀ c (f : D.BHom c a) (g : D.BHom c b),
    ∃ h : D.BHom c p, D.Bcompose h l = f ∧ D.Bcompose h r = g ∧
      ∀ k : D.BHom c p, D.Bcompose k l = f → D.Bcompose k r = g → k = h

theorem BProductCone.hom_ext {a b p c : D.RankObj} {l : D.BHom p a} {r : D.BHom p b}
    (hp : D.BProductCone l r) (f g : D.BHom c p)
    (hl : D.Bcompose f l = D.Bcompose g l) (hr : D.Bcompose f r = D.Bcompose g r) : f = g := by
  obtain ⟨h,_,_,hu⟩ := hp c (D.Bcompose g l) (D.Bcompose g r)
  exact (hu f hl hr).trans (hu g rfl rfl).symm

theorem Bchosen_product (a b : D.RankObj) : D.BProductCone (D.Bleft a b) (D.Bright a b) := by
  intro c f g
  let h : D.BHom c (D.Bprod a b) := D.toBHom (D.M.pairMap (D.fromBHom f) (D.fromBHom g))
  have legs := D.M.pairMap_projections (D.fromBHom f) (D.fromBHom g)
  have hl : D.Bcompose h (D.Bleft a b) = f := by
    apply D.fromBHom_inj
    simpa [h,Bleft,fromBHom_comp,D.from_to_hom] using legs.1
  have hr : D.Bcompose h (D.Bright a b) = g := by
    apply D.fromBHom_inj
    simpa [h,Bright,fromBHom_comp,D.from_to_hom] using legs.2
  refine ⟨h,hl,hr,fun k hkl hkr => ?_⟩
  apply D.fromBHom_inj
  apply D.M.chosen_product_ext
  · have he := congrArg D.fromBHom (hkl.trans hl.symm)
    simpa [Bleft,fromBHom_comp,D.from_to_hom] using he
  · have he := congrArg D.fromBHom (hkr.trans hr.symm)
    simpa [Bright,fromBHom_comp,D.from_to_hom] using he

theorem BproductMap_legs {a b c d : D.RankObj} (f : D.BHom a c) (g : D.BHom b d) :
    D.Bcompose (D.BproductMap f g) (D.Bleft c d) = D.Bcompose (D.Bleft a b) f ∧
    D.Bcompose (D.BproductMap f g) (D.Bright c d) = D.Bcompose (D.Bright a b) g := by
  have he := D.M.productMap_projections (D.fromBHom f) (D.fromBHom g)
  constructor <;> apply D.fromBHom_inj
  · simpa [Bleft,fromBHom_comp,D.fromBHom_productMap,D.from_to_hom] using he.1
  · simpa [Bright,fromBHom_comp,D.fromBHom_productMap,D.from_to_hom] using he.2

/-- Products with different underlying ambient set codes are connected by
actual arrows, with both inverse equations. -/
theorem Bproduct_iso {a b p q : D.RankObj} {pl : D.BHom p a} {pr : D.BHom p b}
    {ql : D.BHom q a} {qr : D.BHom q b} (hp : D.BProductCone pl pr) (hq : D.BProductCone ql qr) :
    ∃ u : D.BHom p q, ∃ v : D.BHom q p,
      D.Bcompose u ql = pl ∧ D.Bcompose u qr = pr ∧
      D.Bcompose v pl = ql ∧ D.Bcompose v pr = qr ∧
      D.Bcompose u v = D.Bidentity p ∧ D.Bcompose v u = D.Bidentity q := by
  obtain ⟨u,ul,ur,_⟩ := hq p pl pr
  obtain ⟨v,vl,vr,_⟩ := hp q ql qr
  refine ⟨u,v,ul,ur,vl,vr,?_,?_⟩
  · apply BProductCone.hom_ext D hp
    · rw [D.Bcomp_assoc,vl,ul,D.Bidentity_comp]
    · rw [D.Bcomp_assoc,vr,ur,D.Bidentity_comp]
  · apply BProductCone.hom_ext D hq
    · rw [D.Bcomp_assoc,ul,vl,D.Bidentity_comp]
    · rw [D.Bcomp_assoc,ur,vr,D.Bidentity_comp]

/-- Ordinary transpose equations for an arbitrary product of C and A. -/
def BTranspose {a b e c q : D.RankObj} (ev : D.BHom (D.Bprod e a) b)
    (ql : D.BHom q c) (qr : D.BHom q a) (f : D.BHom q b) (g : D.BHom c e) : Prop :=
  ∃ w : D.BHom q (D.Bprod e a),
    D.Bcompose w (D.Bleft e a) = D.Bcompose ql g ∧
    D.Bcompose w (D.Bright e a) = qr ∧ D.Bcompose w ev = f

theorem exponential_arbitrary_product {a b e : D.RankObj} (hex : D.BIsExponential a b e) :
    ∃ ev : D.BHom (D.Bprod e a) b,
      ∀ c q (ql : D.BHom q c) (qr : D.BHom q a), D.BProductCone ql qr →
        ∀ f : D.BHom q b, ∃ g : D.BHom c e, D.BTranspose ev ql qr f g ∧
          ∀ k : D.BHom c e, D.BTranspose ev ql qr f k → k = g := by
  obtain ⟨ev,hu⟩ := hex
  refine ⟨ev,fun c q ql qr hq f => ?_⟩
  obtain ⟨u,v,ul,ur,vl,vr,uv,vu⟩ := D.Bproduct_iso (D.Bchosen_product c a) hq
  obtain ⟨g,hg,huniq⟩ := hu c (D.Bcompose u f)
  let w := D.Bcompose v (D.BproductMap g (D.Bidentity a))
  have legs (k : D.BHom c e) := D.BproductMap_legs k (D.Bidentity a)
  refine ⟨g,⟨w,?_,?_,?_⟩,?_⟩
  · dsimp only [w]; rw [D.Bcomp_assoc,(legs g).1,← D.Bcomp_assoc,vl]
  · dsimp only [w]; rw [D.Bcomp_assoc,(legs g).2,D.Bcomp_identity,vr]
  · dsimp only [w]; rw [D.Bcomp_assoc,hg,← D.Bcomp_assoc,vu,D.Bidentity_comp]
  · intro k hk
    obtain ⟨wk,wl,wr,we⟩ := hk
    have eq : D.Bcompose u wk = D.BproductMap k (D.Bidentity a) := by
      apply BProductCone.hom_ext D (D.Bchosen_product e a)
      · rw [D.Bcomp_assoc,wl,← D.Bcomp_assoc,ul,(legs k).1]
      · rw [D.Bcomp_assoc,wr,ur,(legs k).2,D.Bcomp_identity]
    apply huniq k
    rw [← eq,D.Bcomp_assoc,we]

end Holmes.RankData
