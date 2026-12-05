import Holmes.ReferenceCategoryPredicates

/-! Satisfaction of the category formulas via the existing ETCS package.
The quantifiers over object and arrow codes are eliminated by surjectivity,
not by restricting to a selected subset of possible test arrows. -/
namespace Holmes.RankData
universe u
variable {U : Type u} (D : RankData U)

-- Identity and composition are entire clean graph codes.
theorem agraph_category {s : D.A} (hs : D.CoordinateWitness s) : D.AGraphCategory s := by
  constructor
  · intro a ha
    obtain ⟨a,rfl⟩ := D.aobj_exists_rank hs ha
    let f := D.Bidentity a
    refine ⟨D.ambientOfHom f,D.ahom_code hs f,(D.aid_code a f).2 rfl,?_⟩
    rintro g ⟨hg,hi⟩
    obtain ⟨g,rfl⟩ := D.ahom_exists_code hs hg
    exact congrArg D.ambientOfHom ((D.aid_code a g).1 hi)
  · rintro a b c f g ⟨hf,hg⟩
    obtain ⟨a,rfl⟩ := D.aobj_exists_rank hs hf.1
    obtain ⟨b,rfl⟩ := D.aobj_exists_rank hs hf.2.1
    obtain ⟨c,rfl⟩ := D.aobj_exists_rank hs hg.2.1
    obtain ⟨f,rfl⟩ := D.ahom_exists_code hs hf
    obtain ⟨g,rfl⟩ := D.ahom_exists_code hs hg
    let h := D.Bcompose f g
    refine ⟨D.ambientOfHom h,D.ahom_code hs h,(D.acomp_code f g h).2 rfl,?_⟩
    rintro k ⟨hk,hc⟩
    obtain ⟨k,rfl⟩ := D.ahom_exists_code hs hk
    exact congrArg D.ambientOfHom ((D.acomp_code f g k).1 hc).symm

theorem ainitial {s : D.A} (hs : D.CoordinateWitness s) (H : D.SatisfiesETCS) :
    D.AInitial s (D.ambientOfRank D.Bempty) := by
  refine ⟨D.aobj_rank hs _,?_⟩
  intro a ha
  obtain ⟨a,rfl⟩ := D.aobj_exists_rank hs ha
  obtain ⟨f,hu⟩ := H.initial a
  refine ⟨D.ambientOfHom f,D.ahom_code hs f,?_⟩
  intro g hg
  obtain ⟨g,rfl⟩ := D.ahom_exists_code hs hg
  exact congrArg D.ambientOfHom (hu g)

theorem aterminal {s : D.A} (hs : D.CoordinateWitness s) (H : D.SatisfiesETCS) :
    D.ATerminal s (D.ambientOfRank D.one) := by
  refine ⟨D.aobj_rank hs _,?_⟩
  intro a ha
  obtain ⟨a,rfl⟩ := D.aobj_exists_rank hs ha
  obtain ⟨f,hu⟩ := H.terminal a
  refine ⟨D.ambientOfHom f,D.ahom_code hs f,?_⟩
  intro g hg
  obtain ⟨g,rfl⟩ := D.ahom_exists_code hs hg
  exact congrArg D.ambientOfHom (hu g)

/-- Product-cone equivalence, in BOTH directions. Needed for arbitrary
product witnesses appearing in the exponential formula. -/
theorem aproduct_code {s : D.A} (hs : D.CoordinateWitness s) {a b p : D.RankObj}
    (l : D.BHom p a) (r : D.BHom p b) :
    D.AProduct s (D.ambientOfRank a) (D.ambientOfRank b) (D.ambientOfRank p)
      (D.ambientOfHom l) (D.ambientOfHom r) ↔ D.BProductCone l r := by
  constructor
  · rintro ⟨_,_,hp⟩ c f g
    obtain ⟨h,hh,hl,hr,hu⟩ := hp (D.ambientOfRank c) (D.ambientOfHom f) (D.ambientOfHom g)
      ⟨D.ahom_code hs f,D.ahom_code hs g⟩
    obtain ⟨h,rfl⟩ := D.ahom_exists_code hs hh
    refine ⟨h,(D.acomp_code h l f).1 hl,(D.acomp_code h r g).1 hr,?_⟩
    intro k kl kr
    exact D.ambientOfHom_injective (hu (D.ambientOfHom k) ⟨D.ahom_code hs k,
      (D.acomp_code k l f).2 kl,(D.acomp_code k r g).2 kr⟩)
  · intro hp
    refine ⟨D.ahom_code hs l,D.ahom_code hs r,?_⟩
    rintro c f g ⟨hf,hg⟩
    obtain ⟨c,rfl⟩ := D.aobj_exists_rank hs hf.1
    obtain ⟨f,rfl⟩ := D.ahom_exists_code hs hf
    obtain ⟨g,rfl⟩ := D.ahom_exists_code hs hg
    obtain ⟨h,hl,hr,hu⟩ := hp c f g
    refine ⟨D.ambientOfHom h,D.ahom_code hs h,(D.acomp_code h l f).2 hl,
      (D.acomp_code h r g).2 hr,?_⟩
    rintro k ⟨hk,kl,kr⟩
    obtain ⟨k,rfl⟩ := D.ahom_exists_code hs hk
    exact congrArg D.ambientOfHom (hu k ((D.acomp_code k l f).1 kl) ((D.acomp_code k r g).1 kr))

theorem aproducts {s : D.A} (hs : D.CoordinateWitness s) : D.AProducts s := by
  rintro a b ⟨ha,hb⟩
  obtain ⟨a,rfl⟩ := D.aobj_exists_rank hs ha
  obtain ⟨b,rfl⟩ := D.aobj_exists_rank hs hb
  exact ⟨D.ambientOfRank (D.Bprod a b),D.ambientOfHom (D.Bleft a b),D.ambientOfHom (D.Bright a b),
    (D.aproduct_code hs _ _).2 (D.Bchosen_product a b)⟩

theorem aequalizers {s : D.A} (hs : D.CoordinateWitness s) (H : D.SatisfiesETCS) :
    D.AEqualizers s := by
  rintro a b f g ⟨hf,hg⟩
  obtain ⟨a,rfl⟩ := D.aobj_exists_rank hs hf.1
  obtain ⟨b,rfl⟩ := D.aobj_exists_rank hs hf.2.1
  obtain ⟨f,rfl⟩ := D.ahom_exists_code hs hf
  obtain ⟨g,rfl⟩ := D.ahom_exists_code hs hg
  obtain ⟨e,i,hi,hu⟩ := H.equalizers f g
  refine ⟨D.ambientOfRank e,D.ambientOfHom i,D.ahom_code hs i,
    (D.acomm_code i f i g).2 hi,?_⟩
  rintro c h ⟨hh,hcomm⟩
  obtain ⟨c,rfl⟩ := D.aobj_exists_rank hs hh.1
  obtain ⟨h,rfl⟩ := D.ahom_exists_code hs hh
  obtain ⟨k,hk,huniq⟩ := hu c h ((D.acomm_code h f h g).1 hcomm)
  refine ⟨D.ambientOfHom k,D.ahom_code hs k,(D.acomp_code k i h).2 hk,?_⟩
  rintro l ⟨hl,he⟩
  obtain ⟨l,rfl⟩ := D.ahom_exists_code hs hl
  exact congrArg D.ambientOfHom (huniq l ((D.acomp_code l i h).1 he))

/-- The ordinary transpose equation, compared on all possible mediating
arrows. Evaluation's domain uses the chosen product, but test products
need not be the chosen ones. -/
theorem atranspose_code {s : D.A} (hs : D.CoordinateWitness s)
    {a b e c q : D.RankObj} (ev : D.BHom (D.Bprod e a) b)
    (ql : D.BHom q c) (qr : D.BHom q a) (f : D.BHom q b) (g : D.BHom c e) :
    D.ATranspose s (D.ambientOfRank a) (D.ambientOfRank b) (D.ambientOfRank e)
      (D.ambientOfRank (D.Bprod e a)) (D.ambientOfHom (D.Bleft e a))
      (D.ambientOfHom (D.Bright e a)) (D.ambientOfHom ev) (D.ambientOfRank c)
      (D.ambientOfRank q) (D.ambientOfHom ql) (D.ambientOfHom qr)
      (D.ambientOfHom f) (D.ambientOfHom g) ↔ D.BTranspose ev ql qr f g := by
  constructor
  · rintro ⟨_,u,hu,h1,h2,h3⟩
    obtain ⟨u,rfl⟩ := D.ahom_exists_code hs hu
    exact ⟨u,(D.acomm_code u (D.Bleft e a) ql g).1 h1,
      (D.acomp_code u (D.Bright e a) qr).1 h2,(D.acomp_code u ev f).1 h3⟩
  · rintro ⟨u,h1,h2,h3⟩
    exact ⟨D.ahom_code hs g,D.ambientOfHom u,D.ahom_code hs u,
      (D.acomm_code u (D.Bleft e a) ql g).2 h1,
      (D.acomp_code u (D.Bright e a) qr).2 h2,(D.acomp_code u ev f).2 h3⟩

theorem aexponentials {s : D.A} (hs : D.CoordinateWitness s) (H : D.SatisfiesETCS) :
    D.AExponentials s := by
  rintro a b ⟨ha,hb⟩
  obtain ⟨a,rfl⟩ := D.aobj_exists_rank hs ha
  obtain ⟨b,rfl⟩ := D.aobj_exists_rank hs hb
  let e := D.Bexp a b
  obtain ⟨ev,hu⟩ := D.exponential_arbitrary_product (H.exponentials a b)
  refine ⟨D.ambientOfRank e,D.ambientOfRank (D.Bprod e a),D.ambientOfHom (D.Bleft e a),
    D.ambientOfHom (D.Bright e a),D.ambientOfHom ev,
    (D.aproduct_code hs _ _).2 (D.Bchosen_product e a),D.ahom_code hs ev,?_⟩
  rintro c q lc rc f ⟨hq,hf⟩
  have hl : D.AHom s q c lc := hq.1
  have hr : D.AHom s q (D.ambientOfRank a) rc := hq.2.1
  obtain ⟨c,rfl⟩ := D.aobj_exists_rank hs hl.2.1
  obtain ⟨q,rfl⟩ := D.aobj_exists_rank hs hf.1
  obtain ⟨lc,rfl⟩ := D.ahom_exists_code hs hl
  obtain ⟨rc,rfl⟩ := D.ahom_exists_code hs hr
  obtain ⟨f,rfl⟩ := D.ahom_exists_code hs hf
  obtain ⟨g,hg,huniq⟩ := hu c q lc rc ((D.aproduct_code hs lc rc).1 hq) f
  refine ⟨D.ambientOfHom g,(D.atranspose_code hs ev lc rc f g).2 hg,?_⟩
  intro k hk
  obtain ⟨k,rfl⟩ := D.ahom_exists_code hs hk.1
  exact congrArg D.ambientOfHom (huniq k ((D.atranspose_code hs ev lc rc f k).1 hk))

theorem amono_code {s : D.A} (hs : D.CoordinateWitness s) {a b : D.RankObj} (m : D.BHom a b) :
    D.AMono s (D.ambientOfRank a) (D.ambientOfRank b) (D.ambientOfHom m) ↔ D.BIsMono m := by
  constructor
  · rintro ⟨_,hm⟩ c f g hfg
    exact D.ambientOfHom_injective (hm (D.ambientOfRank c) (D.ambientOfHom f) (D.ambientOfHom g)
      ⟨D.ahom_code hs f,D.ahom_code hs g,(D.acomm_code f m g m).2 hfg⟩)
  · intro hm
    refine ⟨D.ahom_code hs m,?_⟩
    rintro c f g ⟨hf,hg,hfg⟩
    obtain ⟨c,rfl⟩ := D.aobj_exists_rank hs hf.1
    obtain ⟨f,rfl⟩ := D.ahom_exists_code hs hf
    obtain ⟨g,rfl⟩ := D.ahom_exists_code hs hg
    exact congrArg D.ambientOfHom (hm c f g ((D.acomm_code f m g m).1 hfg))

theorem aepi_code {s : D.A} (hs : D.CoordinateWitness s) {a b : D.RankObj} (m : D.BHom a b) :
    D.AEpi s (D.ambientOfRank a) (D.ambientOfRank b) (D.ambientOfHom m) ↔ D.BIsEpi m := by
  constructor
  · rintro ⟨_,hm⟩ c f g hfg
    exact D.ambientOfHom_injective (hm (D.ambientOfRank c) (D.ambientOfHom f) (D.ambientOfHom g)
      ⟨D.ahom_code hs f,D.ahom_code hs g,(D.acomm_code m f m g).2 hfg⟩)
  · intro hm
    refine ⟨D.ahom_code hs m,?_⟩
    rintro c f g ⟨hf,hg,hfg⟩
    obtain ⟨c,rfl⟩ := D.aobj_exists_rank hs hf.2.1
    obtain ⟨f,rfl⟩ := D.ahom_exists_code hs hf
    obtain ⟨g,rfl⟩ := D.ahom_exists_code hs hg
    exact congrArg D.ambientOfHom (hm c f g ((D.acomm_code m f m g).1 hfg))

theorem atruth_code {s : D.A} (hs : D.CoordinateWitness s) {a b : D.RankObj}
    (m : D.BHom a b) (truth : D.BHom D.one D.truthValues) (chi : D.BHom b D.truthValues) :
    D.ATruthPullback s (D.ambientOfRank D.one) (D.ambientOfRank D.truthValues)
      (D.ambientOfHom truth) (D.ambientOfRank a) (D.ambientOfRank b)
      (D.ambientOfHom m) (D.ambientOfHom chi) ↔ D.BTruthPullback m truth chi := by
  constructor
  · rintro ⟨_,h1,h2⟩
    constructor
    · intro leg
      exact (D.acomm_code m chi leg truth).1 (h1 _ (D.ahom_code hs leg))
    · intro c h leg he
      obtain ⟨u,hu,hc,huniq⟩ := h2 (D.ambientOfRank c) (D.ambientOfHom h) (D.ambientOfHom leg)
        ⟨D.ahom_code hs h,D.ahom_code hs leg,(D.acomm_code h chi leg truth).2 he⟩
      obtain ⟨u,rfl⟩ := D.ahom_exists_code hs hu
      refine ⟨u,(D.acomp_code u m h).1 hc,?_⟩
      intro v hv
      exact D.ambientOfHom_injective (huniq _ ⟨D.ahom_code hs v,(D.acomp_code v m h).2 hv⟩)
  · rintro ⟨h1,h2⟩
    refine ⟨D.ahom_code hs chi,?_,?_⟩
    · intro leg hl
      obtain ⟨leg,rfl⟩ := D.ahom_exists_code hs hl
      exact (D.acomm_code m chi leg truth).2 (h1 leg)
    · rintro c h leg ⟨hh,hl,hcomm⟩
      obtain ⟨c,rfl⟩ := D.aobj_exists_rank hs hh.1
      obtain ⟨h,rfl⟩ := D.ahom_exists_code hs hh
      obtain ⟨leg,rfl⟩ := D.ahom_exists_code hs hl
      obtain ⟨u,hu,huniq⟩ := h2 c h leg ((D.acomm_code h chi leg truth).1 hcomm)
      refine ⟨D.ambientOfHom u,D.ahom_code hs u,(D.acomp_code u m h).2 hu,?_⟩
      rintro v ⟨hv,hv'⟩
      obtain ⟨v,rfl⟩ := D.ahom_exists_code hs hv
      exact congrArg D.ambientOfHom (huniq v ((D.acomp_code v m h).1 hv'))

theorem aclassifier {s : D.A} (hs : D.CoordinateWitness s) (H : D.SatisfiesETCS) :
    D.AClassifier s (D.ambientOfRank D.one) := by
  obtain ⟨truth,ht⟩ := H.classifier
  refine ⟨D.ambientOfRank D.truthValues,D.ambientOfHom truth,D.ahom_code hs truth,?_⟩
  intro a b m hm
  have hmap := hm.1
  obtain ⟨a,rfl⟩ := D.aobj_exists_rank hs hmap.1
  obtain ⟨b,rfl⟩ := D.aobj_exists_rank hs hmap.2.1
  obtain ⟨m,rfl⟩ := D.ahom_exists_code hs hmap
  obtain ⟨chi,hchi,huniq⟩ := ht a b m ((D.amono_code hs m).1 hm)
  refine ⟨D.ambientOfHom chi,(D.atruth_code hs m truth chi).2 hchi,?_⟩
  intro psi hp
  obtain ⟨psi,rfl⟩ := D.ahom_exists_code hs hp.1
  exact congrArg D.ambientOfHom (huniq psi ((D.atruth_code hs m truth psi).1 hp))

theorem agenerator {s : D.A} (hs : D.CoordinateWitness s) (H : D.SatisfiesETCS) :
    D.AGenerator s (D.ambientOfRank D.one) := by
  rintro a b f g ⟨hf,hg,hp⟩
  obtain ⟨a,rfl⟩ := D.aobj_exists_rank hs hf.1
  obtain ⟨b,rfl⟩ := D.aobj_exists_rank hs hf.2.1
  obtain ⟨f,rfl⟩ := D.ahom_exists_code hs hf
  obtain ⟨g,rfl⟩ := D.ahom_exists_code hs hg
  apply congrArg D.ambientOfHom
  apply H.generator f g
  intro p
  exact (D.acomm_code p f p g).1 (hp _ (D.ahom_code hs p))

theorem anondegenerate {s : D.A} (hs : D.CoordinateWitness s) (H : D.SatisfiesETCS) :
    ¬ ∃ f, D.AHom s (D.ambientOfRank D.one) (D.ambientOfRank D.Bempty) f := by
  rintro ⟨f,hf⟩
  obtain ⟨f,_⟩ := D.ahom_exists_code hs hf
  exact H.nondegenerate ⟨f⟩

theorem anno {s : D.A} (hs : D.CoordinateWitness s) (H : D.SatisfiesETCS) :
    D.ANNO s (D.ambientOfRank D.one) := by
  obtain ⟨n,z,succ,hn⟩ := H.naturalNumbers
  refine ⟨D.ambientOfRank n,D.ambientOfHom z,D.ambientOfHom succ,
    D.ahom_code hs z,D.ahom_code hs succ,?_⟩
  rintro a p f ⟨hp,hf⟩
  obtain ⟨a,rfl⟩ := D.aobj_exists_rank hs hp.2.1
  obtain ⟨p,rfl⟩ := D.ahom_exists_code hs hp
  obtain ⟨f,rfl⟩ := D.ahom_exists_code hs hf
  obtain ⟨g,hz,hsucc,huniq⟩ := hn a p f
  refine ⟨D.ambientOfHom g,D.ahom_code hs g,(D.acomp_code z g p).2 hz,
    (D.acomm_code succ g g f).2 hsucc,?_⟩
  rintro h ⟨hh,h1,h2⟩
  obtain ⟨h,rfl⟩ := D.ahom_exists_code hs hh
  exact congrArg D.ambientOfHom (huniq h ((D.acomp_code z h p).1 h1) ((D.acomm_code succ h h f).1 h2))

theorem asplit_epis {s : D.A} (hs : D.CoordinateWitness s) (H : D.SatisfiesETCS) :
    D.ASplitEpis s := by
  intro a b f hf
  have hm := hf.1
  obtain ⟨a,rfl⟩ := D.aobj_exists_rank hs hm.1
  obtain ⟨b,rfl⟩ := D.aobj_exists_rank hs hm.2.1
  obtain ⟨f,rfl⟩ := D.ahom_exists_code hs hm
  obtain ⟨g,hg⟩ := H.choice f ((D.aepi_code hs f).1 hf)
  refine ⟨D.ambientOfHom g,D.ahom_code hs g,?_⟩
  intro x y
  exact (((D.acomp_code g f (D.Bidentity b)).2 hg x y).symm).trans
    ((D.aid_code b (D.Bidentity b)).2 rfl x y)

theorem aetcs {s : D.A} (hs : D.CoordinateWitness s) (H : D.SatisfiesETCS) : D.AETCS s := by
  exact ⟨D.agraph_category hs,D.ambientOfRank D.Bempty,D.ambientOfRank D.one,
    D.ainitial hs H,D.aterminal hs H,D.aproducts hs,D.aequalizers hs H,D.aexponentials hs H,
    D.aclassifier hs H,D.agenerator hs H,D.anondegenerate hs H,D.anno hs H,D.asplit_epis hs H⟩

end Holmes.RankData
