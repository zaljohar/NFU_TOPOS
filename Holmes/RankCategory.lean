import Holmes.Boffa
import Holmes.NaturalNumbers
import Holmes.FiniteLimits
import Holmes.Power

namespace Holmes.RankData
universe u
variable {U : Type u} (D : RankData U)

/-- Closure needed to restrict the recovered category to the moved rank. -/
theorem prod_in {a b : U} (ha : D.In a) (hb : D.In b) : D.In (D.M.prod a b) := by
  let W := D.M.union (D.M.upair a b)
  let K := D.M.power (D.M.power W)
  have hW : D.In W := D.union_in _ (D.upair_in _ _ ha hb)
  have hK : D.In K := D.power_in _ (D.power_in _ hW)
  apply D.subset_in K _ hK
  intro z hz
  obtain ⟨x,y,hx,hy,rfl⟩ := (D.M.prod_spec a b z).1 hz
  have hxW : D.M.E x W := (D.M.mem_union _ _).2 ⟨a,(D.M.mem_upair _ _ _).2 (Or.inl rfl),hx⟩
  have hyW : D.M.E y W := (D.M.mem_union _ _).2 ⟨b,(D.M.mem_upair _ _ _).2 (Or.inr rfl),hy⟩
  apply (D.M.mem_power _ _).2
  intro q hq
  apply (D.M.mem_power _ _).2
  intro w hw
  rcases (D.M.mem_upair _ _ _).1 hq with hq | hq
  · subst q
    rcases (D.M.mem_upair _ _ _).1 hw with h | h <;> subst w <;> exact hxW
  · subst q
    rcases (D.M.mem_upair _ _ _).1 hw with h | h
    · subst w; exact hxW
    · subst w; exact hyW

theorem graph_in {a b r : U} (ha : D.In a) (hb : D.In b) (hr : D.M.MapOn a b r) : D.In r := by
  apply D.subset_in (D.M.prod a b) r (D.prod_in ha hb)
  intro z hz
  obtain ⟨x,y,rfl,hx,hy⟩ := hr.clean z hz
  exact (D.M.mem_prod _ _ _ _).2 ⟨hx,hy⟩

theorem exp_in {a b : U} (ha : D.In a) (hb : D.In b) : D.In (D.M.exp a b) := by
  apply D.subset_in (D.M.power (D.M.prod a b)) _ (D.power_in _ (D.prod_in ha hb))
  intro q hq
  apply (D.M.mem_power _ _).2
  intro z hz
  obtain ⟨x,y,rfl,hx,hy⟩ := ((D.M.exp_spec a b q).1 hq).clean z hz
  exact (D.M.mem_prod _ _ _ _).2 ⟨hx,hy⟩

abbrev RankObj := {a : U // D.In a}
abbrev BObj := {a : U // D.H a}

def toB (a : D.RankObj) : D.BObj := ⟨D.j a.val,a.val,a.property,rfl⟩
def fromB (b : D.BObj) : D.RankObj := ⟨D.inv b.val,by
  obtain ⟨a,ha,he⟩ := b.property
  rw [he,D.left]; exact ha⟩

theorem from_to (a : D.RankObj) : D.fromB (D.toB a) = a := by
  apply Subtype.ext; exact D.left a.val

theorem to_from (b : D.BObj) : D.toB (D.fromB b) = b := by
  apply Subtype.ext; exact D.right b.val

structure BHom (a b : D.RankObj) where
  code : U
  valid : D.BMapOn (D.j a.val) (D.j b.val) code

def toBHom {a b : D.RankObj} (f : D.M.Hom a.val b.val) : D.BHom a b :=
  ⟨D.encode f.code,D.map_encode a.property b.property f.valid⟩
def fromBHom {a b : D.RankObj} (g : D.BHom a b) : D.M.Hom a.val b.val :=
  ⟨D.decode g.code,D.map_decode a.property b.property g.valid⟩

theorem from_to_hom {a b : D.RankObj} (f : D.M.Hom a.val b.val) : D.fromBHom (D.toBHom f) = f := by
  apply Recovered.Hom.ext
  intro x y
  change D.M.Edge (D.decode (D.encode f.code)) x y ↔ D.M.Edge f.code x y
  rw [D.decode_encode]

theorem BHom.ext {a b : D.RankObj} {f g : D.BHom a b} (h : f.code = g.code) : f = g := by
  cases f
  cases g
  cases h
  rfl

theorem to_from_hom {a b : D.RankObj} (f : D.BHom a b) : D.toBHom (D.fromBHom f) = f :=
  BHom.ext D (D.encode_decode f.code)

theorem toBHom_edge {a b : D.RankObj} (f : D.M.Hom a.val b.val) (x y : U) :
    D.BEdge (D.toBHom f).code x y ↔ D.M.Edge f.code x y := by
  apply D.graph_rep
  intro z hz
  exact D.transitive z _ hz (D.graph_in a.property b.property f.valid)

noncomputable def Bidentity (a : D.RankObj) : D.BHom a a := D.toBHom (D.M.id a.val)
noncomputable def Bcompose {a b c : D.RankObj} (f : D.BHom a b) (g : D.BHom b c) : D.BHom a c :=
  D.toBHom (D.M.comp (D.fromBHom f) (D.fromBHom g))

theorem Bidentity_edge (a : D.RankObj) (x y : U) : D.BEdge (D.Bidentity a).code x y ↔
    D.Bmem x (D.j a.val) ∧ x = y := by
  rw [Bidentity,D.toBHom_edge,D.M.id_edge,D.recover a.property]

theorem Bcompose_edge {a b c : D.RankObj} (f : D.BHom a b) (g : D.BHom b c) (x z : U) :
    D.BEdge (D.Bcompose f g).code x z ↔ ∃ y, D.BEdge f.code x y ∧ D.BEdge g.code y z := by
  rw [Bcompose,D.toBHom_edge,D.M.comp_edge]
  simp only [fromBHom,← D.decode_edge f.valid.sethood,← D.decode_edge g.valid.sethood]

/-- All the displayed finite constructions have rank witnesses. -/
theorem finite_power_exponential_witnesses (a b : D.RankObj) :
    D.In D.M.empty ∧ D.In (D.M.single D.M.empty) ∧
    D.In (D.M.prod a.val b.val) ∧ D.In (D.M.power a.val) ∧ D.In (D.M.exp a.val b.val) :=
  ⟨D.empty_in,D.upair_in _ _ D.empty_in D.empty_in,D.prod_in a.property b.property,
    D.power_in _ a.property,D.exp_in a.property b.property⟩

theorem fromBHom_comp {a b c : D.RankObj} (f : D.BHom a b) (g : D.BHom b c) :
    D.fromBHom (D.Bcompose f g) = D.M.comp (D.fromBHom f) (D.fromBHom g) :=
  D.from_to_hom _

theorem fromBHom_inj {a b : D.RankObj} {f g : D.BHom a b}
    (h : D.fromBHom f = D.fromBHom g) : f = g := by
  simpa only [D.to_from_hom] using congrArg D.toBHom h

def BIsEpi {a b : D.RankObj} (f : D.BHom a b) : Prop :=
  ∀ c (g h : D.BHom b c), D.Bcompose f g = D.Bcompose f h → g = h

theorem Bepi_iff_surj {a b : D.RankObj} (f : D.BHom a b) :
    D.BIsEpi f ↔ D.M.Surj (D.fromBHom f) := by
  let truth : D.RankObj := ⟨D.M.omega2,
    D.upair_in _ _ D.empty_in (D.upair_in _ _ D.empty_in D.empty_in)⟩
  constructor
  · intro he y hy
    classical
    by_cases hs : ∃ x, D.M.Edge (D.fromBHom f).code x y
    · exact hs
    apply False.elim
    let r := D.fromBHom f
    obtain ⟨g,hg⟩ := D.M.characteristic b.val (D.M.single y)
    have hfalse : D.M.E D.M.falseVal D.M.omega2 :=
      (D.M.mem_upair _ _ _).2 (Or.inl rfl)
    obtain ⟨h,hh⟩ := D.M.constant_exists b.val D.M.omega2 D.M.falseVal hfalse
    have coincide (x z w : U) (hz : D.M.Edge r.code x z) :
        D.M.Edge g.code z w ↔ D.M.Edge h.code z w := by
      have hne : ¬ D.M.E z (D.M.single y) := by
        intro hm
        have hz' := (D.M.mem_single _ _).1 hm
        subst z
        exact hs ⟨x,hz⟩
      simp [hg,hh,hne]
    have hcomp : D.M.comp r g = D.M.comp r h := by
      apply Recovered.Hom.ext
      intro x w
      simp only [D.M.comp_edge]
      exact ⟨fun ⟨z,hz,hw⟩ => ⟨z,hz,(coincide x z w hz).1 hw⟩,
        fun ⟨z,hz,hw⟩ => ⟨z,hz,(coincide x z w hz).2 hw⟩⟩
    have heqB : D.toBHom (b := truth) g = D.toBHom (b := truth) h := by
      apply he truth
      unfold Bcompose
      rw [D.from_to_hom,D.from_to_hom]
      exact congrArg D.toBHom hcomp
    have heq : g = h := by
      simpa only [D.from_to_hom] using congrArg D.fromBHom heqB
    have hgtrue := (hg y D.M.trueVal).2
      ⟨hy,Or.inl ⟨(D.M.mem_single _ _).2 rfl,rfl⟩⟩
    rw [heq] at hgtrue
    exact D.M.truth_ne ((hh _ _).1 hgtrue).2
  · intro hf c g h he
    apply D.fromBHom_inj
    apply (D.M.epi_iff_surj _).2 hf c.val
    simpa only [D.fromBHom_comp] using congrArg D.fromBHom he

/-- Well-ordering here concerns sets and subsets represented in the model. -/
def InternalWellOrders : Prop :=
  ∀ a, D.In a → ∃ order,
    (∀ x w, D.M.E x a → D.M.E w a →
      x = w ∨ D.M.Edge order x w ∨ D.M.Edge order w x) ∧
    (∀ i, D.M.Sub i a → (∃ x, D.M.E x i) →
      ∃ x, D.M.E x i ∧ ∀ w, D.M.E w i → ¬ D.M.Edge order w x)

theorem Bchoice_of_wellOrdering (choice : D.InternalWellOrders)
    {a b : D.RankObj} (f : D.BHom a b) (epi : D.BIsEpi f) :
    ∃ s : D.BHom b a, D.Bcompose s f = D.Bidentity b := by
  let g := D.fromBHom f
  obtain ⟨order,compare,least⟩ := choice a.val a.property
  have surj := (D.Bepi_iff_surj f).1 epi
  obtain ⟨s,hs⟩ := D.M.section_of_minimal_fibers g order (by
    intro y hy
    obtain ⟨i,hi⟩ := D.M.separate a.val (edgeF g.code (v 0) (k y))
      (fun x => D.M.Edge g.code x y) (by intro ρ; rfl)
    obtain ⟨x,hx⟩ := surj y hy
    obtain ⟨w,hw,hmin⟩ := least i (fun z hz => ((hi z).1 hz).1)
      ⟨x,(hi x).2 ⟨(D.M.bounds g.valid hx).1,hx⟩⟩
    exact ⟨w,((hi w).1 hw).2,
      fun z hz => hmin z ((hi z).2 ⟨(D.M.bounds g.valid hz).1,hz⟩)⟩) compare
  refine ⟨D.toBHom s,?_⟩
  unfold Bcompose Bidentity
  rw [D.from_to_hom,hs]

/-- The recursion theorem is transported on ambient NFU Kuratowski graphs. -/
theorem Brecursion {n : D.RankObj} {zero : U} {s : D.BHom n n}
    (pn : D.M.InternalPeano n.val zero (D.fromBHom s))
    (a : D.RankObj) (b : U) (hb : D.Bmem b (D.j a.val)) (f : D.BHom a a) :
    ∃ g : D.BHom n a, D.BEdge g.code zero b ∧
      D.Bcompose s g = D.Bcompose g f ∧
      ∀ h : D.BHom n a, D.BEdge h.code zero b →
        D.Bcompose s h = D.Bcompose h f → h = g := by
  obtain ⟨g,hzero,hstep,hunique⟩ :=
    D.M.internal_recursion pn a.val b ((D.recover a.property b).1 hb) (D.fromBHom f)
  refine ⟨D.toBHom g,(D.toBHom_edge g zero b).2 hzero,?_,?_⟩
  · unfold Bcompose
    rw [D.from_to_hom,hstep]
  · intro h hzero' hstep'
    apply D.fromBHom_inj
    rw [D.from_to_hom]
    apply hunique
    · exact (D.decode_edge h.valid.sethood zero b).1 hzero'
    · simpa only [D.fromBHom_comp] using congrArg D.fromBHom hstep'

abbrev one : D.RankObj := ⟨D.M.single D.M.empty,
  D.upair_in _ _ D.empty_in D.empty_in⟩

theorem Bterminal (a : D.RankObj) : ∃ f : D.BHom a D.one, ∀ g, g = f := by
  obtain ⟨f,hf⟩ := D.M.terminal a.val
  refine ⟨D.toBHom f,fun g => D.fromBHom_inj ?_⟩
  exact (hf (D.fromBHom g)).trans (D.from_to_hom (a := a) (b := D.one) f).symm

theorem BwellPointed {a b : D.RankObj} (f g : D.BHom a b)
    (test : ∀ p : D.BHom D.one a, D.Bcompose p f = D.Bcompose p g) : f = g := by
  apply D.fromBHom_inj
  apply Recovered.Hom.ext
  intro x y
  by_cases hx : D.M.E x a.val
  · obtain ⟨p,hp⟩ := D.M.constant_exists D.one.val a.val x hx
    have heq := congrArg D.fromBHom (test (D.toBHom p))
    simp only [D.fromBHom_comp,D.from_to_hom] at heq
    have hgraph (h : D.M.Hom a.val b.val) :
        D.M.Edge (D.M.comp p h).code D.M.empty y ↔ D.M.Edge h.code x y := by
      rw [D.M.comp_edge]
      constructor
      · rintro ⟨w,hw,hy⟩
        have eq := ((hp _ _).1 hw).2
        rwa [eq] at hy
      · intro hy
        exact ⟨x,(hp _ _).2 ⟨(D.M.mem_single _ _).2 rfl,rfl⟩,hy⟩
    rw [← hgraph (D.fromBHom f),← hgraph (D.fromBHom g),heq]
  · exact ⟨fun h => (hx (D.M.bounds (D.fromBHom f).valid h).1).elim,
      fun h => (hx (D.M.bounds (D.fromBHom g).valid h).1).elim⟩

theorem Bnondegenerate : ¬ Nonempty (D.BHom D.one ⟨D.M.empty,D.empty_in⟩) := by
  rintro ⟨f⟩
  obtain ⟨y,hy,_⟩ :=
    (D.fromBHom f).valid.total D.M.empty ((D.M.mem_single _ _).2 rfl)
  exact D.M.mem_empty y hy

theorem Bpeano_of_dedekind {a : D.RankObj} {zero : U} (f : D.BHom a a)
    (hz : D.Bmem zero (D.j a.val)) (miss : ∀ x, ¬ D.BEdge f.code x zero)
    (injective : ∀ x y z, D.BEdge f.code x z → D.BEdge f.code y z → x = y) :
    ∃ n : D.RankObj, ∃ s : D.BHom n n, D.M.InternalPeano n.val zero (D.fromBHom s) := by
  have edge (x y : U) := D.decode_edge f.valid.sethood x y
  obtain ⟨n,hn,s,hs⟩ := D.M.peano_of_dedekind (D.fromBHom f)
    ((D.recover a.property zero).1 hz) (fun x hx => miss x ((edge x zero).2 hx))
    (fun x y z hx hy => injective x y z ((edge x z).2 hx) ((edge y z).2 hy))
  refine ⟨⟨n,D.subset_in _ _ a.property hn⟩,D.toBHom s,?_⟩
  simpa only [D.from_to_hom] using hs

theorem Bidentity_comp {a b : D.RankObj} (f : D.BHom a b) :
    D.Bcompose (D.Bidentity a) f = f := by
  unfold Bcompose Bidentity
  rw [D.from_to_hom,D.M.id_comp,D.to_from_hom]

theorem Bcomp_identity {a b : D.RankObj} (f : D.BHom a b) :
    D.Bcompose f (D.Bidentity b) = f := by
  unfold Bcompose Bidentity
  rw [D.from_to_hom,D.M.comp_id,D.to_from_hom]

theorem Bcomp_assoc {a b c d : D.RankObj}
    (f : D.BHom a b) (g : D.BHom b c) (h : D.BHom c d) :
    D.Bcompose (D.Bcompose f g) h = D.Bcompose f (D.Bcompose g h) := by
  apply D.fromBHom_inj
  simp only [D.fromBHom_comp,D.M.assoc]

theorem Bequalizer {a b : D.RankObj} (f g : D.BHom a b) :
    ∃ e : D.RankObj, ∃ i : D.BHom e a,
      D.Bcompose i f = D.Bcompose i g ∧
        ∀ c (h : D.BHom c a), D.Bcompose h f = D.Bcompose h g →
          ∃ k : D.BHom c e, D.Bcompose k i = h ∧
            ∀ l : D.BHom c e, D.Bcompose l i = h → l = k := by
  obtain ⟨e,he,i,hi,universal⟩ :=
    D.M.equalizer_subset_exists (D.fromBHom f) (D.fromBHom g)
  refine ⟨⟨e,D.subset_in _ _ a.property he⟩,D.toBHom i,?_,?_⟩
  · apply D.fromBHom_inj
    simpa only [D.fromBHom_comp,D.from_to_hom] using hi
  · intro c h hh
    have hh' := congrArg D.fromBHom hh
    simp only [D.fromBHom_comp] at hh'
    obtain ⟨k,hk,huniq⟩ := universal c.val (D.fromBHom h) hh'
    refine ⟨D.toBHom k,?_,?_⟩
    · apply D.fromBHom_inj
      simpa only [D.fromBHom_comp,D.from_to_hom] using hk
    · intro l hl
      apply D.fromBHom_inj
      simp only [D.from_to_hom]
      apply huniq
      simpa only [D.fromBHom_comp,D.from_to_hom] using congrArg D.fromBHom hl

/-- The usual categorical zero and successor equations, with uniqueness. -/
def BNNO (n : D.RankObj) (z : D.BHom D.one n) (s : D.BHom n n) : Prop :=
  ∀ a (p : D.BHom D.one a) (f : D.BHom a a),
    ∃ g : D.BHom n a, D.Bcompose z g = p ∧ D.Bcompose s g = D.Bcompose g f ∧
      ∀ h : D.BHom n a, D.Bcompose z h = p → D.Bcompose s h = D.Bcompose h f → h = g

theorem Bnno_of_peano {n : D.RankObj} {zero : U} {s : D.BHom n n}
    (pn : D.M.InternalPeano n.val zero (D.fromBHom s)) :
    ∃ z, D.BNNO n z s := by
  obtain ⟨z,hz⟩ := D.M.constant_exists D.one.val n.val zero pn.zero_mem
  refine ⟨D.toBHom z,?_⟩
  intro a p f
  obtain ⟨b,hb,hpb⟩ := (D.fromBHom p).valid.total D.M.empty ((D.M.mem_single _ _).2 rfl)
  have point (x y : U) : D.M.Edge (D.fromBHom p).code x y ↔
      D.M.E x D.one.val ∧ y = b := by
    constructor
    · intro he
      have hx := (D.M.bounds (D.fromBHom p).valid he).1
      have eqx := (D.M.mem_single _ _).1 hx
      subst x
      exact ⟨hx,(D.fromBHom p).valid.single _ _ _ he hpb⟩
    · rintro ⟨hx,rfl⟩
      have eqx := (D.M.mem_single _ _).1 hx
      subst x
      exact hpb
  have zeroEq (h : D.BHom n a) :
      D.Bcompose (D.toBHom (a := D.one) z) h = p ↔ D.BEdge h.code zero b := by
    constructor
    · intro eq
      have hcomp := congrArg D.fromBHom eq
      simp only [D.fromBHom_comp,D.from_to_hom] at hcomp
      have hp := hpb
      rw [← hcomp,D.M.comp_edge] at hp
      obtain ⟨w,hw,he⟩ := hp
      have eqw := ((hz _ _).1 hw).2
      rw [eqw] at he
      exact (D.decode_edge h.valid.sethood zero b).2 he
    · intro he
      have he' := (D.decode_edge h.valid.sethood zero b).1 he
      apply D.fromBHom_inj
      simp only [D.fromBHom_comp,D.from_to_hom]
      apply Recovered.Hom.ext
      intro x y
      rw [D.M.comp_edge,point]
      constructor
      · rintro ⟨w,hw,hy⟩
        obtain ⟨hx,eqw⟩ := (hz x w).1 hw
        subst w
        exact ⟨hx,(D.fromBHom h).valid.single zero y b hy he'⟩
      · rintro ⟨hx,rfl⟩
        exact ⟨zero,(hz x zero).2 ⟨hx,rfl⟩,he'⟩
  obtain ⟨g,hzero,hstep,huniq⟩ := D.Brecursion pn a b ((D.recover a.property b).2 hb) f
  exact ⟨g,(zeroEq g).2 hzero,hstep,fun h hzero' hstep' =>
    huniq h ((zeroEq h).1 hzero') hstep'⟩

theorem Bnno_of_dedekind {a : D.RankObj} {zero : U} (f : D.BHom a a)
    (hz : D.Bmem zero (D.j a.val)) (miss : ∀ x, ¬ D.BEdge f.code x zero)
    (injective : ∀ x y z, D.BEdge f.code x z → D.BEdge f.code y z → x = y) :
    ∃ n : D.RankObj, ∃ z : D.BHom D.one n, ∃ s : D.BHom n n, D.BNNO n z s := by
  obtain ⟨n,s,hs⟩ := D.Bpeano_of_dedekind f hz miss injective
  obtain ⟨z,hz⟩ := D.Bnno_of_peano hs
  exact ⟨n,z,s,hz⟩

noncomputable abbrev Bprod (a b : D.RankObj) : D.RankObj :=
  ⟨D.M.prod a.val b.val,D.prod_in a.property b.property⟩

theorem Bproduct (a b : D.RankObj) :
    ∃ l : D.BHom (D.Bprod a b) a, ∃ r : D.BHom (D.Bprod a b) b,
      ∀ c (f : D.BHom c a) (g : D.BHom c b),
        ∃ h : D.BHom c (D.Bprod a b), D.Bcompose h l = f ∧ D.Bcompose h r = g ∧
          ∀ k : D.BHom c (D.Bprod a b), D.Bcompose k l = f →
            D.Bcompose k r = g → k = h := by
  obtain ⟨l,r,universal⟩ := D.M.product_universal a.val b.val
  let l' := D.toBHom (a := D.Bprod a b) l
  let r' := D.toBHom (a := D.Bprod a b) r
  have hl' : D.fromBHom l' = l := D.from_to_hom (a := D.Bprod a b) l
  have hr' : D.fromBHom r' = r := D.from_to_hom (a := D.Bprod a b) r
  refine ⟨l',r',fun c f g => ?_⟩
  obtain ⟨h,hl,hr,hu⟩ := universal c.val (D.fromBHom f) (D.fromBHom g)
  let h' := D.toBHom (b := D.Bprod a b) h
  have hh' : D.fromBHom h' = h := D.from_to_hom (b := D.Bprod a b) h
  refine ⟨h',D.fromBHom_inj ?_,D.fromBHom_inj ?_,?_⟩
  · rw [D.fromBHom_comp,hh',hl']
    exact hl
  · rw [D.fromBHom_comp,hh',hr']
    exact hr
  · intro k hkl hkr
    apply D.fromBHom_inj
    have hkl' := (D.fromBHom_comp k l').symm.trans (congrArg D.fromBHom hkl)
    have hkr' := (D.fromBHom_comp k r').symm.trans (congrArg D.fromBHom hkr)
    exact (hu (D.fromBHom k) (hl' ▸ hkl') (hr' ▸ hkr')).trans hh'.symm

end Holmes.RankData
