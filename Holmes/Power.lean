import Holmes.FiniteLimits

namespace Holmes.Recovered
universe u
variable {U : Type u} (M : Recovered U)

def Sub (a b : U) : Prop := ∀ x, M.E x a → M.E x b

theorem power_incidence (a : U) : ∃ r, M.GSpec r (fun q x =>
    M.E q (M.power a) ∧ M.E x a ∧ M.E x q) :=
  M.graph (M.power a) a (.mem (v 2) (v 1)) (fun q x => M.E x q) (by intro ρ; rfl)

/-- Every represented subset of a product has a unique characteristic map
into the recovered powerset. No class of external subsets is used. -/
theorem power_classification (c a r : U) (hr : M.Sub r (M.prod c a)) :
    ∃ t : M.Hom c (M.power a),
      (∀ z q, M.Edge t.code z q ↔ M.E z c ∧ M.E q (M.power a) ∧
        ∀ x, M.E x q ↔ M.Edge r z x) ∧
      ∀ t' : M.Hom c (M.power a),
        (∀ z q, M.Edge t'.code z q ↔ M.E z c ∧ M.E q (M.power a) ∧
          ∀ x, M.E x q ↔ M.Edge r z x) → t' = t := by
  let φ : Formula U := .all 3 (.iff (.mem (v 3) (v 2)) (edgeF r (v 1) (v 3)))
  obtain ⟨g,hg⟩ := M.graph c (M.power a) φ
    (fun z q => ∀ x, M.E x q ↔ M.Edge r z x) (by
      intro ρ; simp [φ,Formula.eval,Term.eval,Edge,put])
  have hm : M.MapOn c (M.power a) g := M.map_of_spec hg (by
    intro z hz
    obtain ⟨q,hq⟩ := M.separate a (edgeF r (k z) (v 0)) (fun x => M.Edge r z x) (by intro ρ; rfl)
    refine ⟨q,(M.mem_power _ _).2 (fun x hx => ((hq x).1 hx).1),?_⟩
    intro x; rw [hq x]
    exact ⟨And.right,fun he => ⟨((M.mem_prod c a z x).1 (hr _ he)).2,he⟩⟩) (by
    intro z q q' _ _ _ h h'
    exact M.ext (fun x => (h x).trans (h' x).symm))
  let t : M.Hom c (M.power a) := ⟨g,hm⟩
  have ht : ∀ z q, M.Edge t.code z q ↔ M.E z c ∧ M.E q (M.power a) ∧
      ∀ x, M.E x q ↔ M.Edge r z x := fun z q => M.edge_spec hg z q
  refine ⟨t,ht,fun t' ht' => ?_⟩
  apply Hom.ext; intro z q; exact (ht' z q).trans (ht z q).symm

def Inj {a b : U} (f : M.Hom a b) : Prop :=
  ∀ x y z, M.Edge f.code x z → M.Edge f.code y z → x = y
def Surj {a b : U} (f : M.Hom a b) : Prop :=
  ∀ y, M.E y b → ∃ x, M.Edge f.code x y

def Mono {a b : U} (f : M.Hom a b) : Prop :=
  ∀ c (g h : M.Hom c a), M.comp g f = M.comp h f → g = h
def Epi {a b : U} (f : M.Hom a b) : Prop :=
  ∀ c (g h : M.Hom b c), M.comp f g = M.comp f h → g = h

theorem mono_iff_inj {a b : U} (f : M.Hom a b) : M.Mono f ↔ M.Inj f := by
  constructor
  · intro hm x y z hx hy
    let t := M.single M.empty
    obtain ⟨g,hg⟩ := M.constant_exists t a x (M.bounds f.valid hx).1
    obtain ⟨h,hh⟩ := M.constant_exists t a y (M.bounds f.valid hy).1
    have he : M.comp g f = M.comp h f := by
      apply Hom.ext; intro p q; simp only [M.comp_edge,hg,hh]
      constructor
      · rintro ⟨i,⟨hp,hi⟩,hf⟩
        subst i
        have eq := f.valid.single x q z hf hx
        subst q; exact ⟨y,⟨hp,rfl⟩,hy⟩
      · rintro ⟨i,⟨hp,hi⟩,hf⟩
        subst i
        have eq := f.valid.single y q z hf hy
        subst q; exact ⟨x,⟨hp,rfl⟩,hx⟩
    have eq := hm t g h he
    have hgx := (hg M.empty x).2 ⟨(M.mem_single _ _).2 rfl,rfl⟩
    rw [eq] at hgx
    exact ((hh M.empty x).1 hgx).2
  · intro hi c g h he
    apply Hom.ext; intro x y
    constructor
    · intro hxy
      obtain ⟨z,_,hyz⟩ := f.valid.total y (M.bounds g.valid hxy).2
      have hxz := (M.comp_edge g f x z).2 ⟨y,hxy,hyz⟩
      rw [he] at hxz
      obtain ⟨y',hxy',hy'z⟩ := (M.comp_edge h f x z).1 hxz
      have eq := hi y y' z hyz hy'z
      subst y'; exact hxy'
    · intro hxy
      obtain ⟨z,_,hyz⟩ := f.valid.total y (M.bounds h.valid hxy).2
      have hxz := (M.comp_edge h f x z).2 ⟨y,hxy,hyz⟩
      rw [← he] at hxz
      obtain ⟨y',hxy',hy'z⟩ := (M.comp_edge g f x z).1 hxz
      have eq := hi y y' z hyz hy'z
      subst y'; exact hxy'

/-- Every mono is isomorphic over its codomain to a represented subset. -/
theorem mono_image {a b : U} (f : M.Hom a b) (hf : M.Mono f) :
    ∃ i, M.Sub i b ∧ ∃ u : M.Hom a i, ∃ v' : M.Hom i a,
      M.comp u v' = M.id a ∧ M.comp v' u = M.id i ∧
      ∀ x y, M.Edge u.code x y ↔ M.Edge f.code x y := by
  let φ : Formula U := .ex 1 (edgeF f.code (v 1) (v 0))
  obtain ⟨i,hi⟩ := M.separate b φ (fun y => ∃ x, M.Edge f.code x y) (by
    intro ρ; simp [φ,Formula.eval,Term.eval,Edge,put])
  have hinj := (M.mono_iff_inj f).1 hf
  obtain ⟨g,hg⟩ := M.graph a i (edgeF f.code (v 1) (v 2)) (M.Edge f.code) (by intro ρ; rfl)
  obtain ⟨r,hr⟩ := M.graph i a (edgeF f.code (v 2) (v 1)) (fun y x => M.Edge f.code x y) (by intro ρ; rfl)
  let u : M.Hom a i := ⟨g,M.map_of_spec hg (by
    intro x hx; obtain ⟨y,hy,he⟩ := f.valid.total x hx
    exact ⟨y,(hi y).2 ⟨hy,x,he⟩,he⟩) (by
    intro x y z _ _ _ h k; exact f.valid.single x y z h k)⟩
  let v' : M.Hom i a := ⟨r,M.map_of_spec hr (by
    intro y hy; obtain ⟨x,he⟩ := ((hi y).1 hy).2
    exact ⟨x,(M.bounds f.valid he).1,he⟩) (by
    intro y x z _ _ _ h k; exact hinj x z y h k)⟩
  have gu : ∀ x y, M.Edge u.code x y ↔ M.Edge f.code x y := by
    intro x y; change M.Edge g x y ↔ _; rw [M.edge_spec hg]
    exact ⟨fun h => h.2.2,fun he => ⟨(M.bounds f.valid he).1,(hi y).2 ⟨(M.bounds f.valid he).2,x,he⟩,he⟩⟩
  have rv : ∀ y x, M.Edge v'.code y x ↔ M.Edge f.code x y := by
    intro y x; change M.Edge r y x ↔ _; rw [M.edge_spec hr]
    exact ⟨fun h => h.2.2,fun he => ⟨(hi y).2 ⟨(M.bounds f.valid he).2,x,he⟩,(M.bounds f.valid he).1,he⟩⟩
  refine ⟨i,fun y hy => ((hi y).1 hy).1,u,v',?_,?_,gu⟩
  · apply Hom.ext; intro x z; simp only [M.comp_edge,gu,rv,M.id_edge]
    constructor
    · rintro ⟨y,h,k⟩; exact ⟨(M.bounds f.valid h).1,hinj x z y h k⟩
    · rintro ⟨hx,rfl⟩; obtain ⟨y,_,he⟩ := f.valid.total x hx; exact ⟨y,he,he⟩
  · apply Hom.ext; intro y z; simp only [M.comp_edge,gu,rv,M.id_edge]
    constructor
    · rintro ⟨x,h,k⟩; exact ⟨(hi y).2 ⟨(M.bounds f.valid h).2,x,h⟩,f.valid.single x y z h k⟩
    · rintro ⟨hy,rfl⟩; obtain ⟨x,he⟩ := ((hi y).1 hy).2; exact ⟨x,he,he⟩

/-- The two truth values are ordinary recovered sets. -/
def falseVal : U := M.empty
def trueVal : U := M.single M.empty
def omega2 : U := M.upair M.falseVal M.trueVal

theorem truth_ne : M.trueVal ≠ M.falseVal := by
  intro h
  have he : M.E M.empty M.trueVal := (M.mem_single _ _).2 rfl
  rw [h] at he
  exact M.mem_empty _ he

theorem characteristic (a i : U) : ∃ f : M.Hom a M.omega2,
    ∀ x y, M.Edge f.code x y ↔ M.E x a ∧
      ((M.E x i ∧ y = M.trueVal) ∨ (¬ M.E x i ∧ y = M.falseVal)) := by
  classical
  let φ : Formula U := .or (.and (.mem (v 1) (k i)) (.eq (v 2) (k M.trueVal)))
    (.and (.not (.mem (v 1) (k i))) (.eq (v 2) (k M.falseVal)))
  obtain ⟨g,hg⟩ := M.graph a M.omega2 φ
    (fun x y => (M.E x i ∧ y = M.trueVal) ∨ (¬ M.E x i ∧ y = M.falseVal)) (by
      intro ρ; rfl)
  refine ⟨⟨g,M.map_of_spec hg ?_ ?_⟩,?_⟩
  · intro x hx; by_cases hi : M.E x i
    · exact ⟨M.trueVal,(M.mem_upair _ _ _).2 (Or.inr rfl),Or.inl ⟨hi,rfl⟩⟩
    · exact ⟨M.falseVal,(M.mem_upair _ _ _).2 (Or.inl rfl),Or.inr ⟨hi,rfl⟩⟩
  · rintro x y z _ _ _ (⟨hi,rfl⟩ | ⟨hi,rfl⟩) (⟨hj,rfl⟩ | ⟨hj,rfl⟩)
    · rfl
    · exact (hj hi).elim
    · exact (hi hj).elim
    · rfl
  · intro x y; rw [M.edge_spec hg]
    constructor
    · rintro ⟨hx,_,he⟩; exact ⟨hx,he⟩
    · rintro ⟨hx,he⟩
      refine ⟨hx,?_,he⟩
      rcases he with ⟨_,rfl⟩ | ⟨_,rfl⟩
      · exact (M.mem_upair _ _ _).2 (Or.inr rfl)
      · exact (M.mem_upair _ _ _).2 (Or.inl rfl)

/-- The two-element classifier is unique for the prescribed true fiber. -/
theorem classifier_fiber (a i : U) : ∃ f : M.Hom a M.omega2,
    (∀ x, M.Edge f.code x M.trueVal ↔ M.E x a ∧ M.E x i) ∧
    ∀ g : M.Hom a M.omega2,
      (∀ x, M.Edge g.code x M.trueVal ↔ M.E x a ∧ M.E x i) → g = f := by
  classical
  obtain ⟨f,hf⟩ := M.characteristic a i
  have ht : ∀ x, M.Edge f.code x M.trueVal ↔ M.E x a ∧ M.E x i := by
    intro x; rw [hf]; constructor
    · rintro ⟨hx,⟨hi,_⟩ | ⟨_,he⟩⟩
      · exact ⟨hx,hi⟩
      · exact (M.truth_ne he).elim
    · rintro ⟨hx,hi⟩; exact ⟨hx,Or.inl ⟨hi,rfl⟩⟩
  refine ⟨f,ht,?_⟩
  intro g hg; apply Hom.ext; intro x y
  constructor
  · intro he
    obtain ⟨hx,hy⟩ := M.bounds g.valid he
    rcases (M.mem_upair _ _ _).1 hy with rfl | rfl
    · have hn : ¬ M.E x i := by
        intro hi
        have he' := (hg x).2 ⟨hx,hi⟩
        exact M.truth_ne (g.valid.single x M.falseVal M.trueVal he he').symm
      exact (hf _ _).2 ⟨hx,Or.inr ⟨hn,rfl⟩⟩
    · exact (ht x).2 ((hg x).1 he)
  · intro he
    obtain ⟨hx,hy⟩ := M.bounds f.valid he
    obtain ⟨z,_,hg'⟩ := g.valid.total x hx
    have hgf : M.Edge f.code x z := by
      obtain ⟨_,hz⟩ := M.bounds g.valid hg'
      rcases (M.mem_upair _ _ _).1 hz with rfl | rfl
      · have hn : ¬ M.E x i := by
          intro hi
          exact M.truth_ne (g.valid.single x M.falseVal M.trueVal hg' ((hg x).2 ⟨hx,hi⟩)).symm
        exact (hf _ _).2 ⟨hx,Or.inr ⟨hn,rfl⟩⟩
      · exact (ht x).2 ((hg x).1 hg')
    have eq := f.valid.single x y z he hgf
    subst z; exact hg'

theorem epi_iff_surj {a b : U} (f : M.Hom a b) : M.Epi f ↔ M.Surj f := by
  classical
  constructor
  · intro he y hy
    by_cases hn : ∃ x, M.Edge f.code x y
    · exact hn
    apply False.elim
    obtain ⟨g,hg⟩ := M.characteristic b (M.single y)
    have hf : M.E M.falseVal M.omega2 := (M.mem_upair _ _ _).2 (Or.inl rfl)
    obtain ⟨h,hh⟩ := M.constant_exists b M.omega2 M.falseVal hf
    have coincide (x z : U) (hz : M.Edge f.code x z) :
        ∀ w, M.Edge g.code z w ↔ M.Edge h.code z w := by
      intro w
      have hne : ¬ M.E z (M.single y) := by
        intro hm
        have hz' := (M.mem_single _ _).1 hm
        subst z
        exact hn ⟨x,hz⟩
      simp [hg,hh,hne]
    have hcomp : M.comp f g = M.comp f h := by
      apply Hom.ext
      intro x w
      simp only [M.comp_edge]
      exact ⟨fun ⟨z,hz,hw⟩ => ⟨z,hz,(coincide x z hz w).1 hw⟩,
        fun ⟨z,hz,hw⟩ => ⟨z,hz,(coincide x z hz w).2 hw⟩⟩
    have hgtrue := (hg y M.trueVal).2 ⟨hy,Or.inl ⟨(M.mem_single _ _).2 rfl,rfl⟩⟩
    rw [he M.omega2 g h hcomp] at hgtrue
    exact M.truth_ne ((hh _ _).1 hgtrue).2
  · intro hs c g h he
    apply Hom.ext
    intro y z
    by_cases hy : M.E y b
    · obtain ⟨x,hxy⟩ := hs y hy
      constructor
      · intro hg
        have hcomp := (M.comp_edge f g x z).2 ⟨y,hxy,hg⟩
        rw [he] at hcomp
        obtain ⟨w,hw,hz⟩ := (M.comp_edge f h x z).1 hcomp
        have eq := f.valid.single x w y hw hxy
        simpa only [eq] using hz
      · intro hh
        have hcomp := (M.comp_edge f h x z).2 ⟨y,hxy,hh⟩
        rw [← he] at hcomp
        obtain ⟨w,hw,hz⟩ := (M.comp_edge f g x z).1 hcomp
        have eq := f.valid.single x w y hw hxy
        simpa only [eq] using hz
    · exact ⟨fun hg => (hy (M.bounds g.valid hg).1).elim,
        fun hh => (hy (M.bounds h.valid hh).1).elim⟩

/-- An internal selector for a function's nonempty fibers yields a represented
    section. The selector is a set graph, so this uses no external choice of
    values from those fibers. -/
theorem section_of_minimal_fibers {a b : U} (f : M.Hom a b) (order : U)
    (existsLeast : ∀ y, M.E y b → ∃ x,
      M.Edge f.code x y ∧ ∀ w, M.Edge f.code w y → ¬ M.Edge order w x)
    (comparable : ∀ x w, M.E x a → M.E w a →
      x = w ∨ M.Edge order x w ∨ M.Edge order w x) :
    ∃ s : M.Hom b a, M.comp s f = M.id b := by
  let φ : Formula U := .and (edgeF f.code (v 2) (v 1))
    (.all 3 (.imp (edgeF f.code (v 3) (v 1)) (.not (edgeF order (v 3) (v 2)))))
  obtain ⟨r,hr⟩ := M.graph b a φ (fun y x =>
    M.Edge f.code x y ∧ ∀ w, M.Edge f.code w y → ¬ M.Edge order w x) (by
      intro ρ
      simp [φ,Formula.eval,Term.eval,put,Edge])
  let s : M.Hom b a := ⟨r,M.map_of_spec hr (by
    intro y hy
    obtain ⟨x,hx,hmin⟩ := existsLeast y hy
    exact ⟨x,(M.bounds f.valid hx).1,hx,hmin⟩) (by
    intro y x w _ hx hw h1 h2
    rcases comparable x w hx hw with he | hlt | hgt
    · exact he
    · exact (h2.2 x h1.1 hlt).elim
    · exact (h1.2 w h2.1 hgt).elim)⟩
  refine ⟨s,?_⟩
  apply Hom.ext
  intro y z
  rw [M.comp_edge,M.id_edge]
  constructor
  · rintro ⟨x,hs,hf⟩
    obtain ⟨hy,_,hyx,_⟩ := (M.edge_spec hr _ _).1 hs
    exact ⟨hy,f.valid.single x y z hyx hf⟩
  · rintro ⟨hy,rfl⟩
    obtain ⟨x,_,hs⟩ := s.valid.total y hy
    exact ⟨x,hs,((M.edge_spec hr _ _).1 hs).2.2.1⟩

end Holmes.Recovered
