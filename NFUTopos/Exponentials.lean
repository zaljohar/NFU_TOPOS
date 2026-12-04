import NFUTopos.Classifier
namespace NFUTopos
universe u
namespace Expansion
variable {U : Type u} {N : Expansion U} (h : N.Axioms)

def Row (N : Expansion U) (p q R e a b : U) : Prop :=
  ∃ z, N.edge p z a ∧ N.edge q z b ∧ N.mem (N.pair e z) R

def GoodRow (N : Expansion U) (A B p q R e : U) : Prop :=
  ∀ a, N.mem a A → ∃ b, N.mem b B ∧ N.Row p q R e a b ∧
    ∀ c, N.mem c B ∧ N.Row p q R e a c → c = b

def Section (N : Expansion U) (p q r s f x z : U) : Prop :=
  ∃ a b w, N.edge p z a ∧ N.edge q z b ∧ N.edge r w x ∧
    N.edge s w a ∧ N.edge f w b

def CurryRel (N : Expansion U) (X E P p q r s f R x e : U) : Prop :=
  N.mem x X ∧ N.mem e E ∧ ∀ z, N.mem z P →
    (N.mem (N.pair e z) R ↔ N.Section p q r s f x z)

def EvalRel (N : Expansion U) (r s p q R w b : U) : Prop :=
  ∃ e a, N.edge r w e ∧ N.edge s w a ∧ N.Row p q R e a b

include h in
theorem good_rows {A B P p q : U} (hp : N.Joint A B P p q) (E0 R : U) :
    ∃ E, N.isSet E ∧ ∀ e, N.mem e E ↔ N.mem e E0 ∧ N.GoodRow A B p q R e := by
  obtain ⟨rp,hrp⟩ := raw_of_morphism h hp.1
  obtain ⟨rq,hrq⟩ := raw_of_morphism h hp.2.1
  obtain ⟨E,hE,he⟩ := Instances.functional_instance h A B E0 rp rq R
  refine ⟨E,hE,?_⟩
  intro e
  simpa only [raw_edge h hrp,raw_edge h hrq,GoodRow,Row] using he e

include h in
theorem section_exists {A B P p q X Q r s f : U} (hp : N.Joint A B P p q)
    (hq : N.Joint X A Q r s) (hf : N.morphism Q B f) (x : U) :
    ∃ S, N.isSet S ∧ ∀ z, N.mem z S ↔ N.mem z P ∧ N.Section p q r s f x z := by
  obtain ⟨rp,hrp⟩ := raw_of_morphism h hp.1
  obtain ⟨rq,hrq⟩ := raw_of_morphism h hp.2.1
  obtain ⟨rr,hrr⟩ := raw_of_morphism h hq.1
  obtain ⟨rs,hrs⟩ := raw_of_morphism h hq.2.1
  obtain ⟨rf,hrf⟩ := raw_of_morphism h hf
  obtain ⟨S,hS,he⟩ := Instances.section_instance h P rp rq rr rs rf x
  refine ⟨S,hS,?_⟩
  intro z
  simpa only [raw_edge h hrp,raw_edge h hrq,raw_edge h hrr,raw_edge h hrs,
    raw_edge h hrf,Section] using he z

include h in
theorem section_row {A B P p q X Q r s f R x e : U}
    (hp : N.Joint A B P p q) (hq : N.Joint X A Q r s) (hf : N.morphism Q B f)
    (he : ∀ z, N.mem z P → (N.mem (N.pair e z) R ↔ N.Section p q r s f x z)) :
    ∀ a b, N.Row p q R e a b ↔ ∃ w, N.edge r w x ∧ N.edge s w a ∧ N.edge f w b := by
  intro a b
  constructor
  · rintro ⟨z,hp',hq',hm⟩
    obtain ⟨a',b',w,hpa',hqb',hr,hs,hf'⟩ := (he z (edge_typed h hp.1 hp').1).1 hm
    have ea := (edge_functional h hp.1).2.2 z a' a hpa' hp'
    have eb := (edge_functional h hp.2.1).2.2 z b' b hqb' hq'
    exact ⟨w,hr,ea ▸ hs,eb ▸ hf'⟩
  · rintro ⟨w,hr,hs,hf'⟩
    obtain ⟨z,hz,_⟩ := hp.2.2 a b (edge_typed h hq.2.1 hs).2 (edge_typed h hf hf').2
    exact ⟨z,hz.2.1,hz.2.2,(he z hz.1).2 ⟨a,b,w,hz.2.1,hz.2.2,hr,hs,hf'⟩⟩

include h in
theorem section_good {A B P p q X Q r s f R x e : U}
    (hp : N.Joint A B P p q) (hq : N.Joint X A Q r s) (hf : N.morphism Q B f)
    (hx : N.mem x X)
    (he : ∀ z, N.mem z P → (N.mem (N.pair e z) R ↔ N.Section p q r s f x z)) :
    N.GoodRow A B p q R e := by
  have er := section_row h hp hq hf he
  intro a ha
  obtain ⟨w,hw,uw⟩ := hq.2.2 x a hx ha
  obtain ⟨b,hb⟩ := (edge_functional h hf).2.1 w hw.1
  refine ⟨b,(edge_typed h hf hb).2,(er a b).2 ⟨w,hw.2.1,hw.2.2,hb⟩,?_⟩
  rintro c ⟨_,hc⟩
  obtain ⟨w',hr',hs',hf'⟩ := (er a c).1 hc
  have ew := uw w' ⟨(edge_typed h hq.1 hr').1,hr',hs'⟩
  exact (edge_functional h hf).2.2 w c b (ew ▸ hf') hb

include h in
theorem evaluation_map {A B P p q R E Q r s : U}
    (hp : N.Joint A B P p q) (hq : N.Joint E A Q r s)
    (he : ∀ e, N.mem e E → N.GoodRow A B p q R e) :
    ∃ ev, N.morphism Q B ev ∧ ∀ w b, N.edge ev w b ↔ N.EvalRel r s p q R w b := by
  obtain ⟨rr,hrr⟩ := raw_of_morphism h hq.1
  obtain ⟨rs,hrs⟩ := raw_of_morphism h hq.2.1
  obtain ⟨rp,hrp⟩ := raw_of_morphism h hp.1
  obtain ⟨rq,hrq⟩ := raw_of_morphism h hp.2.1
  obtain ⟨v,hv,hm⟩ := Instances.evaluation_instance h rr rs rp rq R
  have raw : N.Raw v (N.EvalRel r s p q R) := by
    refine ⟨hv,?_⟩
    intro z
    rw [hm z]
    simp only [raw_edge h hrr,raw_edge h hrs,raw_edge h hrp,raw_edge h hrq]
    constructor
    · rintro ⟨w,e,a,b,hr',hs',hrow,ez⟩
      exact ⟨w,b,⟨e,a,hr',hs',hrow⟩,ez⟩
    · rintro ⟨w,b,⟨e,a,hr',hs',hrow⟩,ez⟩
      exact ⟨w,e,a,b,hr',hs',hrow,ez⟩
  have func : N.Functional Q B (N.EvalRel r s p q R) := by
    refine ⟨?_,?_,?_⟩
    · rintro w b ⟨e,a,hr',hs',z,_,hq',_⟩
      exact ⟨(edge_typed h hq.1 hr').1,(edge_typed h hp.2.1 hq').2⟩
    · intro w hw
      obtain ⟨e,hr'⟩ := (edge_functional h hq.1).2.1 w hw
      obtain ⟨a,hs'⟩ := (edge_functional h hq.2.1).2.1 w hw
      obtain ⟨b,_,hb,_⟩ := he e (edge_typed h hq.1 hr').2 a (edge_typed h hq.2.1 hs').2
      exact ⟨b,e,a,hr',hs',hb⟩
    · rintro w b c ⟨e,a,hr',hs',hb⟩ ⟨e',a',hr'',hs'',hc⟩
      have ee := (edge_functional h hq.1).2.2 w e' e hr'' hr'
      have ea := (edge_functional h hq.2.1).2.2 w a' a hs'' hs'
      subst e'; subst a'
      obtain ⟨d,_,_,hd⟩ := he e (edge_typed h hq.1 hr').2 a (edge_typed h hq.2.1 hs').2
      obtain ⟨z,hpb,hb',hmb⟩ := hb
      obtain ⟨z',hpc,hc',hmc⟩ := hc
      have hbB := (edge_typed h hp.2.1 hb').2
      have hcB := (edge_typed h hp.2.1 hc').2
      exact (hd b ⟨hbB,z,hpb,hb',hmb⟩).trans (hd c ⟨hcB,z',hpc,hc',hmc⟩).symm
  exact morphism_of_raw h hq.1.1 hp.2.1.2.1 raw func

include h in
theorem curry_map {A B P p q X Q r s f E E0 R : U}
    (hp : N.Joint A B P p q) (hq : N.Joint X A Q r s) (hf : N.morphism Q B f)
    (hE : N.object E) (he : ∀ e, N.mem e E ↔ N.mem e E0 ∧ N.GoodRow A B p q R e)
    (pr : ∀ S, Subset N.toSignature S P → ∃ e, N.mem e E0 ∧ N.represents P R e S ∧
      ∀ e', N.mem e' E0 → N.represents P R e' S → e' = e) :
    ∃ k, N.morphism X E k ∧ ∀ x e, N.edge k x e ↔ N.CurryRel X E P p q r s f R x e := by
  obtain ⟨rp,hrp⟩ := raw_of_morphism h hp.1
  obtain ⟨rq,hrq⟩ := raw_of_morphism h hp.2.1
  obtain ⟨rr,hrr⟩ := raw_of_morphism h hq.1
  obtain ⟨rs,hrs⟩ := raw_of_morphism h hq.2.1
  obtain ⟨rf,hrf⟩ := raw_of_morphism h hf
  obtain ⟨v,hv,hm⟩ := Instances.curry_instance h X E P rp rq rr rs rf R
  have raw : N.Raw v (N.CurryRel X E P p q r s f R) := by
    refine ⟨hv,?_⟩
    intro z
    rw [hm z]
    simp only [raw_edge h hrp,raw_edge h hrq,raw_edge h hrr,raw_edge h hrs,raw_edge h hrf]
    constructor
    · rintro ⟨x,e,hx,he,hs,ez⟩
      exact ⟨x,e,⟨hx,he,fun w hw => ⟨(hs w hw).1,(hs w hw).2⟩⟩,ez⟩
    · rintro ⟨x,e,⟨hx,he,hs⟩,ez⟩
      exact ⟨x,e,hx,he,fun w hw => ⟨(hs w hw).1,(hs w hw).2⟩,ez⟩
  have repr : ∀ x S, (∀ z, N.mem z S ↔ N.mem z P ∧ N.Section p q r s f x z) →
      ∀ e, N.represents P R e S ↔ (∀ z, N.mem z P →
        (N.mem (N.pair e z) R ↔ N.Section p q r s f x z)) := by
    intro x S hs e
    constructor
    · intro hr z hz
      exact (hr z hz).symm.trans ⟨fun hm => ((hs z).1 hm).2,fun hm => (hs z).2 ⟨hz,hm⟩⟩
    · intro hr z hz
      exact ⟨fun hm => (hr z hz).2 ((hs z).1 hm).2,
        fun hm => (hs z).2 ⟨hz,(hr z hz).1 hm⟩⟩
  have func : N.Functional X E (N.CurryRel X E P p q r s f R) := by
    refine ⟨fun x e hr => ⟨hr.1,hr.2.1⟩,?_,?_⟩
    · intro x hx
      obtain ⟨S,hS,hs⟩ := section_exists h hp hq hf x
      obtain ⟨e,he0,hr,_⟩ := pr S ⟨hS,fun z hz => ((hs z).1 hz).1⟩
      have he' := (repr x S hs e).1 hr
      have good := section_good h hp hq hf hx he'
      exact ⟨e,hx,(he e).2 ⟨he0,good⟩,he'⟩
    · intro x e e' h1 h2
      obtain ⟨S,hS,hs⟩ := section_exists h hp hq hf x
      obtain ⟨d,_,_,hu⟩ := pr S ⟨hS,fun z hz => ((hs z).1 hz).1⟩
      exact (hu e ((he e).1 h1.2.1).1 ((repr x S hs e).2 h1.2.2)).trans
        (hu e' ((he e').1 h2.2.1).1 ((repr x S hs e').2 h2.2.2)).symm
  exact morphism_of_raw h hq.1.2.1 hE raw func

include h in
/-- Evaluation at a point is exactly the represented row, regardless of
    how the product of E and A is coded. -/
theorem eval_at {E A V l t ev p q R v e a : U}
    (hl : N.morphism V E l) (ht : N.morphism V A t)
    (eev : ∀ v b, N.edge ev v b ↔ N.EvalRel l t p q R v b)
    (he : N.edge l v e) (ha : N.edge t v a) :
    ∀ b, N.edge ev v b ↔ N.Row p q R e a b := by
  intro b
  constructor
  · intro hv
    obtain ⟨e',a',he',ha',hr⟩ := (eev v b).1 hv
    have eqe := (edge_functional h hl).2.2 v e' e he' he
    have eqa := (edge_functional h ht).2.2 v a' a ha' ha
    exact eqa ▸ (eqe ▸ hr)
  · intro hr
    exact (eev v b).2 ⟨e,a,he,ha,hr⟩

include h in
/-- The mediator of a product has the required components at each point. -/
theorem factor_components {Q V r s l t k f : U}
    (hk : N.morphism Q V k) (hleft : N.commutes l k f r) (hright : N.compEquals t k s)
    {w v x e a : U} (hwv : N.edge k w v) (hwx : N.edge r w x) (hxe : N.edge f x e)
    (hwa : N.edge s w a) : N.edge l v e ∧ N.edge t v a := by
  obtain ⟨v',hv',he'⟩ := (hleft w e).2 ⟨x,hwx,hxe⟩
  obtain ⟨v'',hv'',ha'⟩ := (hright w a).1 hwa
  have e' := (edge_functional h hk).2.2 w v' v hv' hwv
  have e'' := (edge_functional h hk).2.2 w v'' v hv'' hwv
  exact ⟨e' ▸ he',e'' ▸ ha'⟩

include h in
/-- If evaluation factors through a candidate transpose, all its rows are
    forced by that factorization. -/
theorem forced_rows {X A B E Q V P r s l t k f g ev p q R x e : U}
    (hp : N.Joint A B P p q) (hq : N.Joint X A Q r s)
    (hv : N.Joint E A V l t) (hk : N.morphism Q V k)
    (hf : N.morphism Q B f) (hg : N.morphism X E g)
    (eev : ∀ v b, N.edge ev v b ↔ N.EvalRel l t p q R v b)
    (hc : N.commutes l k g r) (hs : N.compEquals t k s) (hf' : N.compEquals ev k f)
    (hxe : N.edge g x e) :
    ∀ a b, N.Row p q R e a b ↔ ∃ w, N.edge r w x ∧ N.edge s w a ∧ N.edge f w b := by
  intro a b
  constructor
  · intro hab
    obtain ⟨z,hza,hzb,hm⟩ := hab
    obtain ⟨w,hw,_⟩ := hq.2.2 x a (edge_typed h hg hxe).1 (edge_typed h hp.1 hza).2
    obtain ⟨v,hv'⟩ := (edge_functional h hk).2.1 w hw.1
    have hcomp := factor_components h hk hc hs hv' hw.2.1 hxe hw.2.2
    have hev := (eval_at h hv.1 hv.2.1 eev hcomp.1 hcomp.2 b).2 ⟨z,hza,hzb,hm⟩
    exact ⟨w,hw.2.1,hw.2.2,(hf' w b).2 ⟨v,hv',hev⟩⟩
  · rintro ⟨w,hwx,hwa,hwb⟩
    obtain ⟨v,hkv,hev⟩ := (hf' w b).1 hwb
    have hcomp := factor_components h hk hc hs hkv hwx hxe hwa
    exact (eval_at h hv.1 hv.2.1 eev hcomp.1 hcomp.2 b).1 hev

include h in
theorem incidence_from_rows {A B P p q r s f R x e : U}
    (hp : N.Joint A B P p q)
    (rows : ∀ a b, N.Row p q R e a b ↔ ∃ w, N.edge r w x ∧ N.edge s w a ∧ N.edge f w b) :
    ∀ z, N.mem z P → (N.mem (N.pair e z) R ↔ N.Section p q r s f x z) := by
  intro z hz
  constructor
  · intro hm
    obtain ⟨a,ha⟩ := (edge_functional h hp.1).2.1 z hz
    obtain ⟨b,hb⟩ := (edge_functional h hp.2.1).2.1 z hz
    obtain ⟨w,hwx,hwa,hwb⟩ := (rows a b).1 ⟨z,ha,hb,hm⟩
    exact ⟨a,b,w,ha,hb,hwx,hwa,hwb⟩
  · rintro ⟨a,b,w,ha,hb,hwx,hwa,hwb⟩
    obtain ⟨z',ha',hb',hm⟩ := (rows a b).2 ⟨w,hwx,hwa,hwb⟩
    obtain ⟨d,_,hu⟩ := hp.2.2 a b (edge_typed h hp.1 ha).2 (edge_typed h hp.2.1 hb).2
    have ez := (hu z' ⟨(edge_typed h hp.1 ha').1,ha',hb'⟩).trans (hu z ⟨hz,ha,hb⟩).symm
    exact ez ▸ hm

include h in
theorem exponential_cones : ∀ A B, N.object A → N.object B → ∃ E V l t ev, N.exponential A B E V l t ev := by
  intro A B hA hB
  obtain ⟨P,p,q,_,hp⟩ := products_and_joint h A B hA hB
  obtain ⟨E0,R,hE0,_,_,pr⟩ := h.pr P hp.1.1
  obtain ⟨E,hE,he⟩ := good_rows h hp E0 R
  have hEobj := subobject_closed h hE0 hE (fun e hem => ((he e).1 hem).1)
  obtain ⟨V,l,t,_,hv⟩ := products_and_joint h E A hEobj hA
  have hvc := joint_product h hv
  obtain ⟨ev,hev,eev⟩ := evaluation_map h hp hv (fun e hem => ((he e).1 hem).2)
  refine ⟨E,V,l,t,ev,hvc,hev,?_⟩
  intro X Q r s f hqc hf
  have hq := cone_joint h hqc
  obtain ⟨g,hg,eg⟩ := curry_map h hp hq hf hEobj he pr
  obtain ⟨c,hc,_⟩ := composition_exists h hq.1 hg
  obtain ⟨k,hk,_⟩ := hvc.2.2 Q c s hc.1 hq.2.1
  have hleft : N.commutes l k g r := by
    intro w e
    exact (hk.2.1 w e).symm.trans (hc.2 w e)
  have forwards : ∀ w b, N.edge f w b → N.compositeEdge ev k w b := by
    intro w b hwb
    have hw := (edge_typed h hf hwb).1
    obtain ⟨x,hwx⟩ := (edge_functional h hq.1).2.1 w hw
    obtain ⟨a,hwa⟩ := (edge_functional h hq.2.1).2.1 w hw
    obtain ⟨e,hxe⟩ := (edge_functional h hg).2.1 x (edge_typed h hq.1 hwx).2
    obtain ⟨v,hkv⟩ := (edge_functional h hk.1).2.1 w hw
    have hcomp := factor_components h hk.1 hleft hk.2.2 hkv hwx hxe hwa
    have hrow := (section_row h hp hq hf ((eg x e).1 hxe).2.2 a b).2 ⟨w,hwx,hwa,hwb⟩
    exact ⟨v,hkv,(eval_at h hv.1 hv.2.1 eev hcomp.1 hcomp.2 b).2 hrow⟩
  have hfac : N.compEquals ev k f := by
    intro w b
    constructor
    · exact forwards w b
    · rintro ⟨v,hkv,heb⟩
      obtain ⟨b',hb'⟩ := (edge_functional h hf).2.1 w (edge_typed h hk.1 hkv).1
      obtain ⟨v',hkv',heb'⟩ := forwards w b' hb'
      have e := (edge_functional h hk.1).2.2 w v' v hkv' hkv
      have eb := (edge_functional h hev).2.2 v b' b (e ▸ heb') heb
      exact eb ▸ hb'
  refine ⟨g,⟨hg,k,hk.1,hleft,hk.2.2,hfac⟩,?_⟩
  rintro g' ⟨hg',k',hk',hc',hs',hf'⟩
  apply morphism_pointwise h hg' hg
  intro x e' e hxe' hxe
  have rows := forced_rows h hp hq hv hk' hf hg' eev hc' hs' hf' hxe'
  have hinc := incidence_from_rows h hp rows
  have hxe'' := (eg x e').2 ⟨(edge_typed h hg' hxe').1,(edge_typed h hg' hxe').2,hinc⟩
  exact (edge_functional h hg).2.2 x e' e hxe'' hxe

end Expansion
end NFUTopos
