import Holmes.RankCategory

namespace Holmes.Recovered

universe u
variable {U : Type u} (M : Recovered U)

noncomputable def pairMap {a b c : U} (f : M.Hom c a) (g : M.Hom c b) :
    M.Hom c (M.prod a b) :=
  Classical.choose (M.pairing_exists f g)

theorem pairMap_edge {a b c : U} (f : M.Hom c a) (g : M.Hom c b) (z w : U) :
    M.Edge (M.pairMap f g).code z w ↔
      ∃ x y, M.Edge f.code z x ∧ M.Edge g.code z y ∧ w = M.pair x y :=
  Classical.choose_spec (M.pairing_exists f g) z w

noncomputable abbrev leftProjection (a b : U) : M.Hom (M.prod a b) a :=
  Classical.choose (M.projections_exist a b)

noncomputable abbrev rightProjection (a b : U) : M.Hom (M.prod a b) b :=
  Classical.choose (Classical.choose_spec (M.projections_exist a b))

noncomputable def productMap {a b c d : U} (f : M.Hom a c) (g : M.Hom b d) :
    M.Hom (M.prod a b) (M.prod c d) :=
  M.pairMap (M.comp (M.leftProjection a b) f) (M.comp (M.rightProjection a b) g)

theorem pairMap_projections {a b c : U} (f : M.Hom c a) (g : M.Hom c b) :
    M.comp (M.pairMap f g) (M.leftProjection a b) = f ∧
      M.comp (M.pairMap f g) (M.rightProjection a b) = g := by
  have ⟨hl,hr⟩ := Classical.choose_spec (Classical.choose_spec (M.projections_exist a b))
  constructor
  · apply Hom.ext
    intro z x
    rw [M.comp_edge]
    constructor
    · rintro ⟨w,hw,he⟩
      obtain ⟨i,j,hi,_,rfl⟩ := (M.pairMap_edge f g z w).1 hw
      obtain ⟨_,y,_,hp⟩ := (hl _ x).1 he
      exact (M.pair_inj hp).1 ▸ hi
    · intro hx
      obtain ⟨y,hy,he⟩ := g.valid.total z (M.bounds f.valid hx).1
      exact ⟨M.pair x y,(M.pairMap_edge f g _ _).2 ⟨x,y,hx,he,rfl⟩,
        (hl _ _).2 ⟨(M.bounds f.valid hx).2,y,hy,rfl⟩⟩
  · apply Hom.ext
    intro z y
    rw [M.comp_edge]
    constructor
    · rintro ⟨w,hw,he⟩
      obtain ⟨i,j,_,hj,rfl⟩ := (M.pairMap_edge f g z w).1 hw
      obtain ⟨_,x,_,hp⟩ := (hr _ y).1 he
      exact (M.pair_inj hp).2 ▸ hj
    · intro hy
      obtain ⟨x,hx,he⟩ := f.valid.total z (M.bounds g.valid hy).1
      exact ⟨M.pair x y,(M.pairMap_edge f g _ _).2 ⟨x,y,he,hy,rfl⟩,
        (hr _ _).2 ⟨(M.bounds g.valid hy).2,x,hx,rfl⟩⟩

theorem productMap_projections {a b c d : U} (f : M.Hom a c) (g : M.Hom b d) :
    M.comp (M.productMap f g) (M.leftProjection c d) =
      M.comp (M.leftProjection a b) f ∧
    M.comp (M.productMap f g) (M.rightProjection c d) =
      M.comp (M.rightProjection a b) g :=
  M.pairMap_projections _ _

theorem productMap_edge {a b c d : U} (f : M.Hom a c) (g : M.Hom b d)
    {x y w : U} (hx : M.E x a) (hy : M.E y b) :
    M.Edge (M.productMap f g).code (M.pair x y) w ↔
      ∃ z t, M.Edge f.code x z ∧ M.Edge g.code y t ∧ w = M.pair z t := by
  let p := M.projections_exist a b
  have hl := (Classical.choose_spec (Classical.choose_spec p)).1
  have hr := (Classical.choose_spec (Classical.choose_spec p)).2
  unfold productMap
  rw [M.pairMap_edge]
  simp only [M.comp_edge]
  constructor
  · rintro ⟨z,t,⟨x',hle,hf⟩,⟨y',hre,hg⟩,rfl⟩
    obtain ⟨_,v,_,he⟩ := (hl _ _).1 hle
    obtain ⟨_,v',_,he'⟩ := (hr _ _).1 hre
    obtain ⟨rfl,_⟩ := M.pair_inj he
    obtain ⟨_,rfl⟩ := M.pair_inj he'
    exact ⟨z,t,hf,hg,rfl⟩
  · rintro ⟨z,t,hf,hg,rfl⟩
    exact ⟨z,t,⟨x,(hl _ _).2 ⟨hx,y,hy,rfl⟩,hf⟩,
      ⟨y,(hr _ _).2 ⟨hy,x,hx,rfl⟩,hg⟩,rfl⟩

def IsExponential (a b e : U) : Prop :=
  ∃ ev : M.Hom (M.prod e a) b, ∀ c (f : M.Hom (M.prod c a) b),
    ∃ t : M.Hom c e, M.comp (M.productMap t (M.id a)) ev = f ∧
      ∀ k : M.Hom c e, M.comp (M.productMap k (M.id a)) ev = f → k = t

theorem exponential_universal (a b : U) : M.IsExponential a b (M.exp a b) := by
  obtain ⟨ev,hev⟩ := M.evaluation_exists a b
  refine ⟨ev,fun c f => ?_⟩
  obtain ⟨t,ht⟩ := M.curry_exists f
  have evalAt (k : M.Hom c (M.exp a b)) {z x y q : U}
      (hk : M.Edge k.code z q) (hx : M.E x a) :
      M.Edge (M.comp (M.productMap k (M.id a)) ev).code (M.pair z x) y ↔
        M.Edge q x y := by
    have ⟨hz,hq⟩ := M.bounds k.valid hk
    rw [M.comp_edge]
    constructor
    · rintro ⟨w,hw,he⟩
      obtain ⟨q',x',hk',hid,rfl⟩ := (M.productMap_edge k (M.id a) hz hx).1 hw
      have eq := k.valid.single z q' q hk' hk
      subst q'
      have e := ((M.id_edge a x x').1 hid).2
      subst x'
      exact (hev q x y hq hx).1 he
    · intro he
      exact ⟨M.pair q x,(M.productMap_edge k (M.id a) hz hx).2
        ⟨q,x,hk,(M.id_edge a x x).2 ⟨hx,rfl⟩,rfl⟩,(hev q x y hq hx).2 he⟩
  refine ⟨t,?_,?_⟩
  · apply Hom.ext
    intro w y
    have point (z x : U) (hz : M.E z c) (hx : M.E x a) :
        M.Edge (M.comp (M.productMap t (M.id a)) ev).code (M.pair z x) y ↔
          M.Edge f.code (M.pair z x) y := by
      obtain ⟨q,_,he⟩ := t.valid.total z hz
      exact (evalAt t he hx).trans (((ht z q).1 he).2.2 x y)
    constructor
    · intro he
      obtain ⟨z,x,hz,hx,rfl⟩ := (M.prod_spec _ _ _).1 (M.bounds
        (M.comp (M.productMap t (M.id a)) ev).valid he).1
      exact (point z x hz hx).1 he
    · intro he
      obtain ⟨z,x,hz,hx,rfl⟩ := (M.prod_spec _ _ _).1 (M.bounds f.valid he).1
      exact (point z x hz hx).2 he
  · intro k hk
    have edge (z q : U) (he : M.Edge k.code z q) : M.Edge t.code z q := by
      have ⟨hz,hq⟩ := M.bounds k.valid he
      refine (ht z q).2 ⟨hz,hq,fun x y => ?_⟩
      classical
      by_cases hx : M.E x a
      · exact (evalAt k he hx).symm.trans (hk ▸ Iff.rfl)
      · exact ⟨fun h => (hx (M.bounds ((M.exp_spec a b q).1 hq) h).1).elim,
          fun h => (hx ((M.mem_prod _ _ _ _).1 (M.bounds f.valid h).1).2).elim⟩
    apply Hom.ext
    intro z q
    refine ⟨edge z q,fun he => ?_⟩
    obtain ⟨q',_,hk'⟩ := k.valid.total z (M.bounds t.valid he).1
    have eq := t.valid.single z q' q (edge z q' hk') he
    exact eq ▸ hk'

end Holmes.Recovered

namespace Holmes.RankData

universe u
variable {U : Type u} (D : RankData U)

noncomputable abbrev Bexp (a b : D.RankObj) : D.RankObj :=
  ⟨D.M.exp a.val b.val,D.exp_in a.property b.property⟩

noncomputable def BproductMap {a b c d : D.RankObj} (f : D.BHom a c) (g : D.BHom b d) :
    D.BHom (D.Bprod a b) (D.Bprod c d) :=
  D.toBHom (D.M.productMap (D.fromBHom f) (D.fromBHom g))

theorem fromBHom_productMap {a b c d : D.RankObj} (f : D.BHom a c) (g : D.BHom b d) :
    D.fromBHom (D.BproductMap f g) = D.M.productMap (D.fromBHom f) (D.fromBHom g) :=
  D.from_to_hom (a := D.Bprod a b) (b := D.Bprod c d) _

def BIsExponential (a b e : D.RankObj) : Prop :=
  ∃ ev : D.BHom (D.Bprod e a) b, ∀ c (f : D.BHom (D.Bprod c a) b),
    ∃ t : D.BHom c e, D.Bcompose (D.BproductMap t (D.Bidentity a)) ev = f ∧
      ∀ k : D.BHom c e, D.Bcompose (D.BproductMap k (D.Bidentity a)) ev = f → k = t

theorem Bexponential (a b : D.RankObj) : D.BIsExponential a b (D.Bexp a b) := by
  obtain ⟨ev,universal⟩ := D.M.exponential_universal a.val b.val
  let ev' := D.toBHom (a := D.Bprod (D.Bexp a b) a) (b := b) ev
  have hev' : D.fromBHom ev' = ev := D.from_to_hom (a := D.Bprod (D.Bexp a b) a) (b := b) ev
  have hid : D.fromBHom (D.Bidentity a) = D.M.id a.val := D.from_to_hom _
  refine ⟨ev',fun c f => ?_⟩
  obtain ⟨t,ht,hu⟩ := universal c.val (D.fromBHom f)
  let t' := D.toBHom (a := c) (b := D.Bexp a b) t
  have htt' : D.fromBHom t' = t := D.from_to_hom (a := c) (b := D.Bexp a b) t
  refine ⟨t',D.fromBHom_inj ?_,fun k hk => D.fromBHom_inj ?_⟩
  · rw [D.fromBHom_comp,D.fromBHom_productMap,htt',hid,hev']
    exact ht
  · have he := congrArg D.fromBHom hk
    rw [D.fromBHom_comp,D.fromBHom_productMap,hid,hev'] at he
    exact (hu (D.fromBHom k) he).trans htt'.symm

end Holmes.RankData
