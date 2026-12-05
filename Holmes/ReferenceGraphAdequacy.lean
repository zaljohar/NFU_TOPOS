import Holmes.LexicalAdequacy

/-! Exact all-code graph comparison on the actual NFU carrier. The `clean`
condition is indispensable: edge equality alone does not determine a set
with arbitrary non-pair members. -/
namespace Holmes.RankData
open Holmes.ReferenceTargetSyntax
open Holmes.ModelTheory.ZCSourceSyntax.Relational
universe u
variable {U : Type u} (D : RankData U)

theorem put_here {A : Type u} (ρ : Val A) (i : Nat) (x : A) : put ρ i x i = x := by
  simp [put]

theorem put_elsewhere {A : Type u} (ρ : Val A) (i j : Nat) (x : A) (h : j ≠ i) :
    put ρ i x j = ρ j := by simp [put,h]

theorem BMapOn.bounds {a b g x y : U} (h : D.BMapOn a b g)
    (he : D.BEdge g x y) : D.Bmem x a ∧ D.Bmem y b := by
  obtain ⟨z,w,hp,hz,hw⟩ := h.clean _ he
  obtain ⟨rfl,rfl⟩ := D.Bpair_inj hp
  exact ⟨hz,hw⟩

theorem BMapOn.edge_in {a b g x y : U} (h : D.BMapOn a b g)
    (he : D.BEdge g x y) : D.In x ∧ D.In y :=
  ⟨D.bmem_in (BMapOn.bounds D h he).1,D.bmem_in (BMapOn.bounds D h he).2⟩

theorem BMapOn.edge_ext {a b c d f g : U} (hf : D.BMapOn a b f) (hg : D.BMapOn c d g)
    (he : ∀ x y, D.BEdge f x y ↔ D.BEdge g x y) : f = g := by
  apply D.b_ext hf.sethood hg.sethood
  intro p
  constructor
  · intro hp
    obtain ⟨x,y,rfl,_,_⟩ := hf.clean p hp
    exact (he x y).1 hp
  · intro hp
    obtain ⟨x,y,rfl,_,_⟩ := hg.clean p hp
    exact (he x y).2 hp

theorem object_set {a : U} (ha : D.H a) : D.BSet a := by
  obtain ⟨x,hx,rfl⟩ := ha
  exact D.rep_set (fun y hy => D.transitive y x hy hx)

/-- Every rank object is represented by its actual ambient set, and every
ambient arrow between two such objects is literally a BHom code. -/
def ambientOfRank (a : D.RankObj) : D.Ambient := ⟨D.j a.val,D.j_in a.property⟩
def ambientOfHom {a b : D.RankObj} (f : D.BHom a b) : D.Ambient :=
  ⟨f.code,D.bset_in f.valid.sethood⟩

theorem ambientOfRank_injective {a b : D.RankObj}
    (h : D.ambientOfRank a = D.ambientOfRank b) : a = b :=
  Subtype.ext (D.j_inj (congrArg Subtype.val h))

theorem ambientOfHom_injective {a b : D.RankObj} {f g : D.BHom a b}
    (h : D.ambientOfHom f = D.ambientOfHom g) : f = g :=
  BHom.ext D (congrArg Subtype.val h)

theorem ambientOfRank_surjective {a : D.Ambient} (ha : D.H a.val) :
    ∃ r : D.RankObj, D.ambientOfRank r = a := by
  obtain ⟨x,hx,he⟩ := ha
  exact ⟨⟨x,hx⟩,Subtype.ext he.symm⟩

theorem ambientOfHom_surjective {a b : D.RankObj} {g : D.Ambient}
    (hg : D.BMapOn (D.ambientOfRank a).val (D.ambientOfRank b).val g.val) :
    ∃ f : D.BHom a b, D.ambientOfHom f = g :=
  ⟨⟨g.val,hg⟩,Subtype.ext rfl⟩

/-- Fully explicit semantic meaning of the reference MapOn formula. It
requires domain and codomain sethood, even for an empty graph. -/
def AmbientMap (a b g : D.Ambient) : Prop :=
  D.BSet a.val ∧ D.BSet b.val ∧ D.BMapOn a.val b.val g.val

theorem mapOn_restricted (a b g : D.Ambient) :
    D.AmbientMap a b g ↔
    (D.BSet a.val ∧ D.BSet b.val ∧ D.BSet g.val ∧
      (∀ p : D.Ambient, D.Bmem p.val g.val → ∃ x y : D.Ambient,
        D.Bmem x.val a.val ∧ D.Bmem y.val b.val ∧ p.val = D.Bpair x.val y.val) ∧
      ∀ x : D.Ambient, D.Bmem x.val a.val → ∃ y : D.Ambient,
        D.Bmem y.val b.val ∧ D.BEdge g.val x.val y.val ∧
        ∀ z : D.Ambient, D.BEdge g.val x.val z.val → z = y) := by
  constructor
  · rintro ⟨ha,hb,hg⟩
    refine ⟨ha,hb,hg.sethood,?_,?_⟩
    · intro p hp
      obtain ⟨x,y,he,hx,hy⟩ := hg.clean p.val hp
      exact ⟨⟨x,D.bmem_in hx⟩,⟨y,D.bmem_in hy⟩,hx,hy,he⟩
    · intro x hx
      obtain ⟨y,hy,he⟩ := hg.total x.val hx
      exact ⟨⟨y,D.bmem_in hy⟩,hy,he,fun z hz => Subtype.ext (hg.single _ _ _ hz he)⟩
  · rintro ⟨ha,hb,hg,hclean,htotal⟩
    have clean (p : U) (hp : D.Bmem p g.val) : ∃ x y, p = D.Bpair x y ∧ D.Bmem x a.val ∧ D.Bmem y b.val := by
      obtain ⟨x,y,hx,hy,he⟩ := hclean ⟨p,D.bmem_in hp⟩ hp
      exact ⟨x.val,y.val,he,hx,hy⟩
    have bounds (x y : U) (h : D.BEdge g.val x y) : D.Bmem x a.val ∧ D.Bmem y b.val := by
      obtain ⟨z,w,hp,hz,hw⟩ := clean _ h
      obtain ⟨rfl,rfl⟩ := D.Bpair_inj hp
      exact ⟨hz,hw⟩
    refine ⟨ha,hb,⟨hg,clean,?_,?_⟩⟩
    · intro x hx
      obtain ⟨y,hy,he,_⟩ := htotal ⟨x,D.bmem_in hx⟩ hx
      exact ⟨y.val,hy,he⟩
    · intro x y z hy hz
      obtain ⟨hx,hy'⟩ := bounds x y hy
      have hz' := (bounds x z hz).2
      obtain ⟨w,_,_,hu⟩ := htotal ⟨x,D.bmem_in hx⟩ hx
      exact (congrArg Subtype.val (hu ⟨y,D.bmem_in hy'⟩ hy)).trans
        (congrArg Subtype.val (hu ⟨z,D.bmem_in hz'⟩ hz)).symm

/-- `simp` unfolds only logical builders, then uses the already drafted
pair/edge correctness lemmas. All freshness side conditions are natural
number inequalities from the fresh-index builder. -/
theorem reference_mapOn (ρ : Val D.Ambient) (a b g n : Nat)
    (ha : a < n) (hb : b < n) (hg : g < n) :
    D.RefEval ρ (MapOn a b g n) ↔ D.AmbientMap (ρ a) (ρ b) (ρ g) := by
  rw [D.mapOn_restricted]
  simp (disch := omega) only [MapOn, andF, allF, exF, impF, setF, memF, eqF,
    eval_conj, eval_ex, eval, D.reference_pair, D.reference_edge, put_here,
    put_elsewhere, ambientSet, ambientMember, ambientPair, ambientUPair, Bpair, Bsingle,
    Subtype.ext_iff]

theorem reference_single (ρ : Val D.Ambient) (a p n : Nat) (ha : a < n) (hp : p < n) :
    D.RefEval ρ (Single a p n) ↔ (ρ p).val = D.Bsingle (ρ a).val := by
  rw [Single,D.reference_upair _ _ _ _ _ ha ha hp]
  exact ⟨fun he => congrArg Subtype.val he,fun he => Subtype.ext he⟩

theorem reference_injective (ρ : Val D.Ambient) (g n : Nat) (hg : g < n)
    (hmap : ∃ a b, D.BMapOn a b (ρ g).val) :
    D.RefEval ρ (Injective g n) ↔
      ∀ x y z, D.BEdge (ρ g).val x z → D.BEdge (ρ g).val y z → x = y := by
  obtain ⟨a,b,hm⟩ := hmap
  have aux : D.RefEval ρ (Injective g n) ↔ ∀ x y z : D.Ambient,
      D.BEdge (ρ g).val x.val z.val → D.BEdge (ρ g).val y.val z.val → x = y := by
    simp (disch := omega) only [Injective,allF,impF,andF,eqF,eval,eval_conj,
      D.reference_edge,put_here,put_elsewhere,and_imp]
  rw [aux]
  constructor
  · intro h x y z hx hy
    have h1 := BMapOn.edge_in D hm hx
    have h2 := BMapOn.edge_in D hm hy
    exact congrArg Subtype.val (h ⟨x,h1.1⟩ ⟨y,h2.1⟩ ⟨z,h1.2⟩ hx hy)
  · intro h x y z hx hy
    exact Subtype.ext (h x.val y.val z.val hx hy)

/-- Range agreement uses precisely the graph S supplied by Holmes. -/
theorem reference_obj (ρ : Val D.Ambient) (s a n : Nat) (hs : s < n) (ha : a < n)
    (edges : ∀ u y, D.BEdge (ρ s).val u y ↔ ∃ x, D.In x ∧ u = D.Bsingle x ∧ y = D.j x) :
    D.RefEval ρ (Obj s a n) ↔ D.H (ρ a).val := by
  have aux : D.RefEval ρ (Obj s a n) ↔ D.BSet (ρ a).val ∧
      ∃ x : D.Ambient, D.BEdge (ρ s).val (D.Bsingle x.val) (ρ a).val := by
    simp (disch := omega) only [Obj,andF,exF,setF,eval_conj,eval_ex,eval,
      D.reference_single,D.reference_edge,put_here,put_elsewhere,ambientSet]
    constructor
    · rintro ⟨h,x,w,he,hg⟩
      exact ⟨h,x,he ▸ hg⟩
    · rintro ⟨h,x,hg⟩
      exact ⟨h,x,D.ambientUPair x x,rfl,hg⟩
  rw [aux,← D.rangeObject_correct edges]
  constructor
  · rintro ⟨_,x,he⟩
    exact ⟨x.val,x.property,he⟩
  · rintro ⟨x,hx,he⟩
    exact ⟨D.object_set ((D.rangeObject_correct edges _).1 ⟨x,hx,he⟩),⟨x,hx⟩,he⟩

theorem reference_hom (ρ : Val D.Ambient) (s a b g n : Nat)
    (hs : s < n) (ha : a < n) (hb : b < n) (hg : g < n)
    (edges : ∀ u y, D.BEdge (ρ s).val u y ↔ ∃ x, D.In x ∧ u = D.Bsingle x ∧ y = D.j x) :
    D.RefEval ρ (Hom s a b g n) ↔
      D.H (ρ a).val ∧ D.H (ρ b).val ∧ D.BMapOn (ρ a).val (ρ b).val (ρ g).val := by
  simp only [Hom,andF,eval_conj,D.reference_obj _ _ _ _ hs ha edges,
    D.reference_obj _ _ _ _ hs hb edges,D.reference_mapOn _ _ _ _ _ ha hb hg,AmbientMap]
  constructor
  · rintro ⟨h1,h2,_,_,h3⟩; exact ⟨h1,h2,h3⟩
  · rintro ⟨h1,h2,h3⟩; exact ⟨h1,h2,D.object_set h1,D.object_set h2,h3⟩

/-- Code equality in the category is equality of the entire ambient graph,
not just a stipulated equivalence of arrows. -/
theorem comp_edges_iff {a b c : D.RankObj} (f : D.BHom a b) (g : D.BHom b c)
    (h : D.BHom a c) :
    (∀ x z : D.Ambient, D.BEdge h.code x.val z.val ↔
      ∃ y : D.Ambient, D.BEdge f.code x.val y.val ∧ D.BEdge g.code y.val z.val) ↔
      D.Bcompose f g = h := by
  constructor
  · intro hh
    apply BHom.ext D
    apply BMapOn.edge_ext D (D.Bcompose f g).valid h.valid
    intro x z
    rw [D.Bcompose_edge]
    constructor
    · rintro ⟨y,hxy,hyz⟩
      have hx := (BMapOn.edge_in D f.valid hxy).1
      have hy := (BMapOn.edge_in D f.valid hxy).2
      have hz := (BMapOn.edge_in D g.valid hyz).2
      exact (hh ⟨x,hx⟩ ⟨z,hz⟩).2 ⟨⟨y,hy⟩,hxy,hyz⟩
    · intro he
      have ⟨hx,hz⟩ := BMapOn.edge_in D h.valid he
      obtain ⟨y,hy,hz'⟩ := (hh ⟨x,hx⟩ ⟨z,hz⟩).1 he
      exact ⟨y.val,hy,hz'⟩
  · rintro rfl x z
    rw [D.Bcompose_edge]
    exact ⟨fun ⟨y,hy,hz⟩ => ⟨⟨y,(BMapOn.edge_in D f.valid hy).2⟩,hy,hz⟩,
      fun ⟨y,hy,hz⟩ => ⟨y.val,hy,hz⟩⟩

theorem id_edges_iff (a : D.RankObj) (f : D.BHom a a) :
    (∀ x y : D.Ambient, D.BEdge f.code x.val y.val ↔
      D.Bmem x.val (D.j a.val) ∧ x = y) ↔ f = D.Bidentity a := by
  constructor
  · intro hh
    apply BHom.ext D
    apply BMapOn.edge_ext D f.valid (D.Bidentity a).valid
    intro x y
    rw [D.Bidentity_edge]
    constructor
    · intro he
      have ⟨hx,hy⟩ := BMapOn.edge_in D f.valid he
      obtain ⟨hm,eq⟩ := (hh ⟨x,hx⟩ ⟨y,hy⟩).1 he
      exact ⟨hm,congrArg Subtype.val eq⟩
    · rintro ⟨hx,rfl⟩
      exact (hh ⟨x,D.bmem_in hx⟩ ⟨x,D.bmem_in hx⟩).2 ⟨hx,rfl⟩
  · rintro rfl x y
    rw [D.Bidentity_edge]
    exact and_congr_right (fun _ => ⟨Subtype.ext,congrArg Subtype.val⟩)

end Holmes.RankData
