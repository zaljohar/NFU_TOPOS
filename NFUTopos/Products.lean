import NFUTopos.GraphCalculus
namespace NFUTopos
universe u
namespace Expansion
variable {U : Type u} {N : Expansion U} (h : N.Axioms)

/-- Pointwise formulation of the product universal property. -/
def Joint (N : Expansion U) (A B P p q : U) : Prop :=
  N.morphism P A p ∧ N.morphism P B q ∧
  ∀ a b, N.mem a A → N.mem b B →
    UniqueWitness (fun z => N.mem z P ∧ N.edge p z a ∧ N.edge q z b)

def PairRel (N : Expansion U) (f g p q x z : U) : Prop :=
  ∃ a b, N.edge f x a ∧ N.edge g x b ∧ N.edge p z a ∧ N.edge q z b

include h in
theorem raw_mediator {X A B P f g p q : U} (hf : N.morphism X A f)
    (hg : N.morphism X B g) (hp : N.morphism P A p) (hq : N.morphism P B q) :
    ∃ r, N.Raw r (N.PairRel f g p q) := by
  obtain ⟨rf,hrf⟩ := raw_of_morphism h hf
  obtain ⟨rg,hrg⟩ := raw_of_morphism h hg
  obtain ⟨rp,hrp⟩ := raw_of_morphism h hp
  obtain ⟨rq,hrq⟩ := raw_of_morphism h hq
  obtain ⟨r,hr,hm⟩ := Instances.mediator_instance h rf rg rp rq
  refine ⟨r,hr,?_⟩
  intro z
  constructor
  · intro hz
    obtain ⟨x,w,a,b,hf',hg',hp',hq',e⟩ := (hm z).1 hz
    exact ⟨x,w,⟨a,b,(raw_edge h hrf x a).1 hf',(raw_edge h hrg x b).1 hg',
      (raw_edge h hrp w a).1 hp',(raw_edge h hrq w b).1 hq'⟩,e⟩
  · rintro ⟨x,w,⟨a,b,hf',hg',hp',hq'⟩,e⟩
    exact (hm z).2 ⟨x,w,a,b,(raw_edge h hrf x a).2 hf',(raw_edge h hrg x b).2 hg',
      (raw_edge h hrp w a).2 hp',(raw_edge h hrq w b).2 hq',e⟩

include h in
theorem factor_pair {X A B P f g p q k : U}
    (hf : N.morphism X A f) (hg : N.morphism X B g)
    (hp : N.morphism P A p) (hq : N.morphism P B q)
    (hk : N.morphism X P k) (he : ∀ x z, N.edge k x z ↔ N.PairRel f g p q x z) :
    N.compEquals p k f ∧ N.compEquals q k g := by
  have ff := edge_functional h hf
  have fg := edge_functional h hg
  have fp := edge_functional h hp
  have fq := edge_functional h hq
  have fk := edge_functional h hk
  constructor
  · intro x a
    constructor
    · intro ha
      obtain ⟨z,hz⟩ := fk.2.1 x (ff.1 x a ha).1
      obtain ⟨a',b',hf',_,hp',_⟩ := (he x z).1 hz
      have ea := ff.2.2 x a' a hf' ha
      exact ⟨z,hz,ea ▸ hp'⟩
    · rintro ⟨z,hz,ha⟩
      obtain ⟨a',b',hf',_,hp',_⟩ := (he x z).1 hz
      exact (fp.2.2 z a' a hp' ha) ▸ hf'
  · intro x b
    constructor
    · intro hb
      obtain ⟨z,hz⟩ := fk.2.1 x (fg.1 x b hb).1
      obtain ⟨a',b',_,hg',_,hq'⟩ := (he x z).1 hz
      exact ⟨z,hz,(fg.2.2 x b' b hg' hb) ▸ hq'⟩
    · rintro ⟨z,hz,hb⟩
      obtain ⟨a',b',_,hg',_,hq'⟩ := (he x z).1 hz
      exact (fq.2.2 z b' b hq' hb) ▸ hg'

include h in
theorem joint_product {A B P p q : U} (hj : N.Joint A B P p q) : N.productCone A B P p q := by
  refine ⟨hj.1,hj.2.1,?_⟩
  intro X f g hf hg
  have ff := edge_functional h hf
  have fg := edge_functional h hg
  have fp := edge_functional h hj.1
  have fq := edge_functional h hj.2.1
  obtain ⟨r,hr⟩ := raw_mediator h hf hg hj.1 hj.2.1
  have hfun : N.Functional X P (N.PairRel f g p q) := by
    refine ⟨?_,?_,?_⟩
    · rintro x z ⟨a,b,ha,_,hp,_⟩
      exact ⟨(ff.1 x a ha).1,(fp.1 z a hp).1⟩
    · intro x hx
      obtain ⟨a,ha⟩ := ff.2.1 x hx
      obtain ⟨b,hb⟩ := fg.2.1 x hx
      obtain ⟨z,hz,_⟩ := hj.2.2 a b (ff.1 x a ha).2 (fg.1 x b hb).2
      exact ⟨z,a,b,ha,hb,hz.2.1,hz.2.2⟩
    · rintro x z w ⟨a,b,ha,hb,hp,hq⟩ ⟨a',b',ha',hb',hp',hq'⟩
      have ea := ff.2.2 x a' a ha' ha
      have eb := fg.2.2 x b' b hb' hb
      subst a'; subst b'
      obtain ⟨v,_,hu⟩ := hj.2.2 a b (ff.1 x a ha).2 (fg.1 x b hb).2
      exact (hu z ⟨(fp.1 z a hp).1,hp,hq⟩).trans (hu w ⟨(fp.1 w a hp').1,hp',hq'⟩).symm
  obtain ⟨k,hk,he⟩ := morphism_of_raw h hf.1 hj.1.1 hr hfun
  have hfac := factor_pair h hf hg hj.1 hj.2.1 hk he
  refine ⟨k,⟨hk,hfac.1,hfac.2⟩,?_⟩
  intro k' hk'
  have hfk := edge_functional h hk
  have hfk' := edge_functional h hk'.1
  apply morphism_ext h hk'.1 hk
  intro x z
  constructor
  · intro hz
    obtain ⟨a,ha⟩ := fp.2.1 z (hfk'.1 x z hz).2
    obtain ⟨b,hb⟩ := fq.2.1 z (hfk'.1 x z hz).2
    exact (he x z).2 ⟨a,b,(hk'.2.1 x a).2 ⟨z,hz,ha⟩,
      (hk'.2.2 x b).2 ⟨z,hz,hb⟩,ha,hb⟩
  · intro hz
    obtain ⟨w,hw⟩ := hfk'.2.1 x (hfk.1 x z hz).1
    obtain ⟨a,ha⟩ := fp.2.1 w (hfk'.1 x w hw).2
    obtain ⟨b,hb⟩ := fq.2.1 w (hfk'.1 x w hw).2
    have hw' := (he x w).2 ⟨a,b,(hk'.2.1 x a).2 ⟨w,hw,ha⟩,
      (hk'.2.2 x b).2 ⟨w,hw,hb⟩,ha,hb⟩
    exact (hfk.2.2 x w z hw' hz) ▸ hw

include h in
theorem cone_joint {A B P p q : U} (hc : N.productCone A B P p q) : N.Joint A B P p q := by
  refine ⟨hc.1,hc.2.1,?_⟩
  intro a b ha hb
  obtain ⟨o,ho,_⟩ := empty_object h
  obtain ⟨T,hT,ht⟩ := singleton_object h o (h.f3 o ho.1)
  have hot := (ht o).2 rfl
  obtain ⟨f,hf,fe⟩ := constant_morphism h T A a hT hc.1.2.1 ha
  obtain ⟨g,hg,ge⟩ := constant_morphism h T B b hT hc.2.1.2.1 hb
  obtain ⟨k,hk,hu⟩ := hc.2.2 T f g hf hg
  have fk := edge_functional h hk.1
  obtain ⟨z,hz⟩ := fk.2.1 o hot
  obtain ⟨z',hz',hp⟩ := (hk.2.1 o a).1 ((fe o a).2 ⟨hot,rfl⟩)
  obtain ⟨z'',hz'',hq⟩ := (hk.2.2 o b).1 ((ge o b).2 ⟨hot,rfl⟩)
  have ep := fk.2.2 o z' z hz' hz
  have eq := fk.2.2 o z'' z hz'' hz
  refine ⟨z,⟨(fk.1 o z hz).2,ep ▸ hp,eq ▸ hq⟩,?_⟩
  intro w hw
  obtain ⟨l,hl,le⟩ := constant_morphism h T P w hT hc.1.1 hw.1
  have hlp : N.compEquals p l f := by
    intro x y
    rw [fe x y]
    constructor
    · rintro ⟨hx,ey⟩
      exact ⟨w,(le x w).2 ⟨hx,rfl⟩,ey.symm ▸ hw.2.1⟩
    · rintro ⟨v,hv,hp'⟩
      obtain ⟨hx,ev⟩ := (le x v).1 hv
      subst v
      exact ⟨hx,(edge_functional h hc.1).2.2 w y a hp' hw.2.1⟩
  have hlq : N.compEquals q l g := by
    intro x y
    rw [ge x y]
    constructor
    · rintro ⟨hx,ey⟩
      exact ⟨w,(le x w).2 ⟨hx,rfl⟩,ey.symm ▸ hw.2.2⟩
    · rintro ⟨v,hv,hq'⟩
      obtain ⟨hx,ev⟩ := (le x v).1 hv
      subst v
      exact ⟨hx,(edge_functional h hc.2.1).2.2 w y b hq' hw.2.2⟩
  have el := hu l ⟨hl,hlp,hlq⟩
  have hwk := (le o w).2 ⟨hot,rfl⟩
  rw [el] at hwk
  exact fk.2.2 o w z hwk hz

include h in
/-- Internal coded product and explicit projections. -/
theorem products_and_joint (A B : U) (hA : N.object A) (hB : N.object B) :
    ∃ P p q, N.product A B P ∧ N.Joint A B P p q := by
  obtain ⟨lA,hlA⟩ := lf_raw h A hA
  obtain ⟨lB,hlB⟩ := lf_raw h B hB
  let R : U → U → U → Prop := fun a b z => ∃ u v,
    N.mem (N.pair a u) lA ∧ N.mem (N.pair b v) lB ∧ z = N.pair u v
  have typed : ∀ a b z, R a b z → N.mem a A ∧ N.mem b B := by
    rintro a b z ⟨u,v,hu,hv,_⟩
    exact ⟨((raw_edge h hlA a u).1 hu).1,((raw_edge h hlB b v).1 hv).1⟩
  have existsR : ∀ a b, N.mem a A → N.mem b B → ∃ z, R a b z := by
    intro a b ha hb
    obtain ⟨u,hu⟩ := hA.2 a ha
    obtain ⟨v,hv⟩ := hB.2 b hb
    exact ⟨N.pair u v,u,v,(raw_edge h hlA a u).2 ⟨ha,hu⟩,
      (raw_edge h hlB b v).2 ⟨hb,hv⟩,rfl⟩
  have forward : ∀ a b z w, R a b z → R a b w → z = w := by
    rintro a b z w ⟨u,v,hu,hv,ez⟩ ⟨u',v',hu',hv',ew⟩
    have eu := (h.f1 a u a u' ((raw_edge h hlA a u).1 hu).2 ((raw_edge h hlA a u').1 hu').2).1 rfl
    have ev := (h.f1 b v b v' ((raw_edge h hlB b v).1 hv).2 ((raw_edge h hlB b v').1 hv').2).1 rfl
    exact ez.trans ((show N.pair u v = N.pair u' v' by rw [eu,ev]).trans ew.symm)
  have backward : ∀ a b c d z, R a b z → R c d z → a = c ∧ b = d := by
    rintro a b c d z ⟨u,v,hu,hv,ez⟩ ⟨u',v',hu',hv',ew⟩
    obtain ⟨eu,ev⟩ := h.base.pair_injective _ _ _ _ (ez.symm.trans ew)
    exact ⟨(h.f1 a u c u' ((raw_edge h hlA a u).1 hu).2 ((raw_edge h hlA c u').1 hu').2).2 eu,
      (h.f1 b v d v' ((raw_edge h hlB b v).1 hv).2 ((raw_edge h hlB d v').1 hv').2).2 ev⟩
  obtain ⟨P,hP,hm⟩ := Instances.prod_instance h lA lB
  have pm : ∀ z, N.mem z P ↔ ∃ a b, R a b z := by
    intro z
    exact hm z
  have hprod : N.product A B P := by
    refine ⟨hP,?_⟩
    intro z
    constructor
    · intro hz
      obtain ⟨a,b,u,v,hu,hv,e⟩ := (pm z).1 hz
      obtain ⟨ha,hu'⟩ := (raw_edge h hlA a u).1 hu
      obtain ⟨hb,hv'⟩ := (raw_edge h hlB b v).1 hv
      exact ⟨a,b,u,v,ha,hb,hu',hv',e⟩
    · rintro ⟨a,b,u,v,ha,hb,hu,hv,e⟩
      exact (pm z).2 ⟨a,b,u,v,(raw_edge h hlA a u).2 ⟨ha,hu⟩,
        (raw_edge h hlB b v).2 ⟨hb,hv⟩,e⟩
  have hobj := coded_product_object h hprod
  obtain ⟨rf,hrf,mf⟩ := Instances.fst_instance h lA lB
  obtain ⟨rs,hrs,ms⟩ := Instances.snd_instance h lA lB
  let L : U → U → Prop := fun z a => ∃ b, R a b z
  let K : U → U → Prop := fun z b => ∃ a, R a b z
  have rawf : N.Raw rf L := by
    refine ⟨hrf,?_⟩
    intro z
    constructor
    · intro hz
      obtain ⟨a,b,u,v,hu,hv,e⟩ := (mf z).1 hz
      exact ⟨N.pair u v,a,⟨b,u,v,hu,hv,rfl⟩,e⟩
    · rintro ⟨w,a,⟨b,u,v,hu,hv,ew⟩,e⟩
      exact (mf z).2 ⟨a,b,u,v,hu,hv,e.trans (congrArg (fun t => N.pair t a) ew)⟩
  have raws : N.Raw rs K := by
    refine ⟨hrs,?_⟩
    intro z
    constructor
    · intro hz
      obtain ⟨a,b,u,v,hu,hv,e⟩ := (ms z).1 hz
      exact ⟨N.pair u v,b,⟨a,u,v,hu,hv,rfl⟩,e⟩
    · rintro ⟨w,b,⟨a,u,v,hu,hv,ew⟩,e⟩
      exact (ms z).2 ⟨a,b,u,v,hu,hv,e.trans (congrArg (fun t => N.pair t b) ew)⟩
  have funcf : N.Functional P A L := by
    refine ⟨?_,?_,?_⟩
    · rintro z a ⟨b,hr⟩
      exact ⟨(pm z).2 ⟨a,b,hr⟩,(typed a b z hr).1⟩
    · intro z hz
      obtain ⟨a,b,hr⟩ := (pm z).1 hz
      exact ⟨a,b,hr⟩
    · rintro z a c ⟨b,hr⟩ ⟨d,hr'⟩
      exact (backward a b c d z hr hr').1
  have funcs : N.Functional P B K := by
    refine ⟨?_,?_,?_⟩
    · rintro z b ⟨a,hr⟩
      exact ⟨(pm z).2 ⟨a,b,hr⟩,(typed a b z hr).2⟩
    · intro z hz
      obtain ⟨a,b,hr⟩ := (pm z).1 hz
      exact ⟨b,a,hr⟩
    · rintro z b d ⟨a,hr⟩ ⟨c,hr'⟩
      exact (backward a b c d z hr hr').2
  obtain ⟨p,hp,ep⟩ := morphism_of_raw h hobj hA rawf funcf
  obtain ⟨q,hq,eq⟩ := morphism_of_raw h hobj hB raws funcs
  refine ⟨P,p,q,hprod,hp,hq,?_⟩
  intro a b ha hb
  obtain ⟨z,hz⟩ := existsR a b ha hb
  refine ⟨z,⟨(pm z).2 ⟨a,b,hz⟩,(ep z a).2 ⟨b,hz⟩,(eq z b).2 ⟨a,hz⟩⟩,?_⟩
  intro w hw
  obtain ⟨b',hb'⟩ := (ep w a).1 hw.2.1
  obtain ⟨a',ha'⟩ := (eq w b).1 hw.2.2
  have e := (backward a b' a' b w hb' ha').2
  subst b'
  exact forward a b w z hb' hz

include h in
theorem products_from_axioms : N.products := by
  intro A B hA hB
  obtain ⟨P,p,q,hprod,_⟩ := products_and_joint h A B hA hB
  exact ⟨P,hprod⟩

include h in
theorem product_cones : ∀ A B, N.object A → N.object B → ∃ P p q, N.productCone A B P p q := by
  intro A B hA hB
  obtain ⟨P,p,q,_,hj⟩ := products_and_joint h A B hA hB
  exact ⟨P,p,q,joint_product h hj⟩
end Expansion
end NFUTopos
