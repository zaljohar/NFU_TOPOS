import Holmes.Logic

namespace Holmes.Recovered
universe u
variable {U : Type u} (M : Recovered U)

structure MapOn (a b g : U) : Prop where
  clean : ∀ z, M.E z g → ∃ x y, z = M.pair x y ∧ M.E x a ∧ M.E y b
  total : ∀ x, M.E x a → ∃ y, M.E y b ∧ M.Edge g x y
  single : ∀ x y z, M.Edge g x y → M.Edge g x z → y = z

theorem bounds {a b g x y : U} (h : M.MapOn a b g) (he : M.Edge g x y) :
    M.E x a ∧ M.E y b := by
  obtain ⟨i,j,hij,hi,hj⟩ := h.clean _ he
  obtain ⟨rfl,rfl⟩ := M.pair_inj hij
  exact ⟨hi,hj⟩

theorem map_of_spec {a b g : U} {P : U → U → Prop}
    (h : M.GSpec g (fun x y => M.E x a ∧ M.E y b ∧ P x y))
    (ht : ∀ x, M.E x a → ∃ y, M.E y b ∧ P x y)
    (hu : ∀ x y z, M.E x a → M.E y b → M.E z b → P x y → P x z → y = z) :
    M.MapOn a b g := by
  constructor
  · intro z hz
    obtain ⟨x,y,he,hx,hy,_⟩ := (h z).1 hz
    exact ⟨x,y,he,hx,hy⟩
  · intro x hx
    obtain ⟨y,hy,hp⟩ := ht x hx
    exact ⟨y,hy,(M.edge_spec h x y).2 ⟨hx,hy,hp⟩⟩
  · intro x y z hy hz
    obtain ⟨hx,hy',hp⟩ := (M.edge_spec h x y).1 hy
    obtain ⟨_,hz',hq⟩ := (M.edge_spec h x z).1 hz
    exact hu x y z hx hy' hz' hp hq

theorem map_ext {a b g h : U} (hg : M.MapOn a b g) (hh : M.MapOn a b h)
    (he : ∀ x y, M.Edge g x y ↔ M.Edge h x y) : g = h := by
  apply M.ext
  intro z
  constructor
  · intro hz
    obtain ⟨x,y,rfl,_,_⟩ := hg.clean z hz
    exact (he x y).1 hz
  · intro hz
    obtain ⟨x,y,rfl,_,_⟩ := hh.clean z hz
    exact (he x y).2 hz

theorem identity_exists (a : U) : ∃ g, M.MapOn a a g ∧
    ∀ x y, M.Edge g x y ↔ M.E x a ∧ x = y := by
  obtain ⟨g,h⟩ := M.graph a a (.eq (v 1) (v 2)) (fun x y => x = y) (by
    intro ρ; rfl)
  refine ⟨g,M.map_of_spec h (fun x hx => ⟨x,hx,rfl⟩) ?_,?_⟩
  · intro x y z _ _ _ hy hz; exact hy.symm.trans hz
  · intro x y; rw [M.edge_spec h]; constructor
    · rintro ⟨hx,_,he⟩; exact ⟨hx,he⟩
    · rintro ⟨hx,rfl⟩; exact ⟨hx,hx,rfl⟩

theorem composition_exists {a b c g h : U} (hg : M.MapOn a b g) (hh : M.MapOn b c h) :
    ∃ r, M.MapOn a c r ∧ ∀ x z, M.Edge r x z ↔ ∃ y, M.Edge g x y ∧ M.Edge h y z := by
  let φ : Formula U := .ex 3 (.and (edgeF g (v 1) (v 3)) (edgeF h (v 3) (v 2)))
  obtain ⟨r,hr⟩ := M.graph a c φ (fun x z => ∃ y, M.Edge g x y ∧ M.Edge h y z) (by
    intro ρ; simp [φ, Formula.eval, Term.eval, Edge, put])
  refine ⟨r,M.map_of_spec hr ?_ ?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := hg.total x hx
    obtain ⟨z,hz,hyz⟩ := hh.total y hy
    exact ⟨z,hz,y,hxy,hyz⟩
  · rintro x z w _ _ _ ⟨y,hxy,hyz⟩ ⟨y',hxy',hyw⟩
    have he := hg.single x y y' hxy hxy'
    subst y'
    exact hh.single y z w hyz hyw
  · intro x z; rw [M.edge_spec hr]
    constructor
    · exact fun h => h.2.2
    · rintro ⟨y,hxy,hyz⟩
      exact ⟨(M.bounds hg hxy).1,(M.bounds hh hyz).2,y,hxy,hyz⟩

/-- Morphisms retain an actual graph code. -/
structure Hom (a b : U) where
  code : U
  valid : M.MapOn a b code

namespace Hom
variable {M}
theorem ext {a b : U} {f g : M.Hom a b}
    (h : ∀ x y, M.Edge f.code x y ↔ M.Edge g.code x y) : f = g := by
  have he := M.map_ext f.valid g.valid h
  cases f; cases g; cases he; rfl
end Hom

noncomputable def id (a : U) : M.Hom a a :=
  ⟨Classical.choose (M.identity_exists a),(Classical.choose_spec (M.identity_exists a)).1⟩
theorem id_edge (a x y : U) : M.Edge (M.id a).code x y ↔ M.E x a ∧ x = y :=
  (Classical.choose_spec (M.identity_exists a)).2 x y
noncomputable def comp {a b c : U} (f : M.Hom a b) (g : M.Hom b c) : M.Hom a c :=
  ⟨Classical.choose (M.composition_exists f.valid g.valid),
    (Classical.choose_spec (M.composition_exists f.valid g.valid)).1⟩
theorem comp_edge {a b c : U} (f : M.Hom a b) (g : M.Hom b c) (x z : U) :
    M.Edge (M.comp f g).code x z ↔ ∃ y, M.Edge f.code x y ∧ M.Edge g.code y z :=
  (Classical.choose_spec (M.composition_exists f.valid g.valid)).2 x z

theorem id_comp {a b : U} (f : M.Hom a b) : M.comp (M.id a) f = f := by
  apply Hom.ext; intro x z
  rw [M.comp_edge]
  constructor
  · rintro ⟨y,hy,hz⟩
    obtain ⟨_,rfl⟩ := (M.id_edge a x y).1 hy
    exact hz
  · intro h; exact ⟨x,(M.id_edge a x x).2 ⟨(M.bounds f.valid h).1,rfl⟩,h⟩

theorem comp_id {a b : U} (f : M.Hom a b) : M.comp f (M.id b) = f := by
  apply Hom.ext; intro x z
  rw [M.comp_edge]
  constructor
  · rintro ⟨y,hy,hz⟩
    obtain ⟨_,rfl⟩ := (M.id_edge b y z).1 hz
    exact hy
  · intro h; exact ⟨z,h,(M.id_edge b z z).2 ⟨(M.bounds f.valid h).2,rfl⟩⟩

theorem assoc {a b c d : U} (f : M.Hom a b) (g : M.Hom b c) (h : M.Hom c d) :
    M.comp (M.comp f g) h = M.comp f (M.comp g h) := by
  apply Hom.ext; intro x w
  simp only [M.comp_edge]
  constructor
  · rintro ⟨z,⟨y,hxy,hyz⟩,hzw⟩; exact ⟨y,hxy,z,hyz,hzw⟩
  · rintro ⟨y,hxy,z,hyz,hzw⟩; exact ⟨z,⟨y,hxy,hyz⟩,hzw⟩

/-- Terminal and initial universal properties on represented graphs. -/
def Terminal (t : U) : Prop := ∀ a, ∃ f : M.Hom a t, ∀ g : M.Hom a t, g = f
def Initial (t : U) : Prop := ∀ a, ∃ f : M.Hom t a, ∀ g : M.Hom t a, g = f

theorem constant_exists (a b y : U) (hy : M.E y b) : ∃ f : M.Hom a b,
    ∀ x z, M.Edge f.code x z ↔ M.E x a ∧ z = y := by
  obtain ⟨g,hg⟩ := M.graph a b (.eq (v 2) (k y)) (fun _ z => z = y) (by intro ρ; rfl)
  refine ⟨⟨g,M.map_of_spec hg (fun x _ => ⟨y,hy,rfl⟩) ?_⟩,?_⟩
  · intro x z w _ _ _ hz hw; exact hz.trans hw.symm
  · intro x z; rw [M.edge_spec hg]; constructor
    · rintro ⟨hx,_,he⟩; exact ⟨hx,he⟩
    · rintro ⟨hx,rfl⟩; exact ⟨hx,hy,rfl⟩

theorem terminal : M.Terminal (M.single M.empty) := by
  intro a
  obtain ⟨f,hf⟩ := M.constant_exists a (M.single M.empty) M.empty ((M.mem_single _ _).2 rfl)
  refine ⟨f,fun g => ?_⟩
  apply Hom.ext; intro x y; rw [hf]
  constructor
  · intro he
    obtain ⟨hx,hy⟩ := M.bounds g.valid he
    exact ⟨hx,(M.mem_single _ _).1 hy⟩
  · rintro ⟨hx,rfl⟩
    obtain ⟨z,hz,he⟩ := g.valid.total x hx
    have hz' := (M.mem_single _ _).1 hz
    subst z; exact he

theorem initial : M.Initial M.empty := by
  intro a
  have hg : M.MapOn M.empty a M.empty := by
    constructor
    · intro z hz; exact (M.mem_empty z hz).elim
    · intro x hx; exact (M.mem_empty x hx).elim
    · intro x y z h _; exact (M.mem_empty _ h).elim
  refine ⟨⟨M.empty,hg⟩,fun g => ?_⟩
  apply Hom.ext; intro x y
  constructor
  · intro h; exact (M.mem_empty x (M.bounds g.valid h).1).elim
  · intro h; exact (M.mem_empty _ h).elim

/-- Exact exponential-object construction: graph names are recovered sets,
not the ambient NFU codes. -/
def FunPred (a b q : U) : Prop := M.MapOn a b q

def functionalF (a b : U) (q : Term U) : Formula U :=
  .and (.all 3 (.imp (.mem (v 3) q) (.ex 4 (.ex 5 (.and (.eq (v 3) (pairT (v 4) (v 5)))
    (.and (.mem (v 4) (k a)) (.mem (v 5) (k b))))))))
  (.and (.all 3 (.imp (.mem (v 3) (k a)) (.ex 4 (.and (.mem (v 4) (k b)) (.mem (pairT (v 3) (v 4)) q)))))
    (.all 3 (.all 4 (.all 5 (.imp (.and (.mem (pairT (v 3) (v 4)) q) (.mem (pairT (v 3) (v 5)) q)) (.eq (v 4) (v 5)))))))

theorem functional_eval (a b : U) (ρ : Val U) :
    (functionalF a b (v 0)).eval M.E M.pair ρ ↔ M.MapOn a b (ρ 0) := by
  simp [functionalF, Formula.eval, Term.eval, put]
  constructor
  · rintro ⟨hc,ht,hu⟩; exact ⟨hc,ht,fun x y z h k => hu x y z h k⟩
  · intro h; exact ⟨h.clean,h.total,h.single⟩

theorem exponential_exists (a b : U) : ∃ e, ∀ q, M.E q e ↔ M.MapOn a b q := by
  obtain ⟨e,he⟩ := M.separate (M.power (M.prod a b)) (functionalF a b (v 0))
    (M.MapOn a b) (M.functional_eval a b)
  refine ⟨e,fun q => ?_⟩
  rw [he q]
  constructor
  · exact And.right
  · intro h
    refine ⟨(M.mem_power _ _).2 ?_,h⟩
    intro z hz
    obtain ⟨x,y,rfl,hx,hy⟩ := h.clean z hz
    exact (M.mem_prod a b x y).2 ⟨hx,hy⟩

noncomputable def exp (a b : U) : U := Classical.choose (M.exponential_exists a b)
theorem exp_spec (a b q : U) : M.E q (M.exp a b) ↔ M.MapOn a b q :=
  Classical.choose_spec (M.exponential_exists a b) q

/-- Evaluation is an actual recovered graph on the internal product. -/
theorem evaluation_exists (a b : U) : ∃ f : M.Hom (M.prod (M.exp a b) a) b,
    ∀ q x y, M.E q (M.exp a b) → M.E x a →
      (M.Edge f.code (M.pair q x) y ↔ M.Edge q x y) := by
  let φ : Formula U := .ex 3 (.ex 4 (.and (.eq (v 1) (pairT (v 3) (v 4)))
    (.mem (pairT (v 4) (v 2)) (v 3))))
  obtain ⟨g,hg⟩ := M.graph (M.prod (M.exp a b) a) b φ
    (fun z y => ∃ q x, z = M.pair q x ∧ M.Edge q x y) (by
      intro ρ; simp [φ,Formula.eval,Term.eval,Edge,put])
  refine ⟨⟨g,M.map_of_spec hg ?_ ?_⟩,?_⟩
  · intro z hz
    obtain ⟨q,x,hq,hx,rfl⟩ := (M.prod_spec _ _ z).1 hz
    obtain ⟨y,hy,he⟩ := ((M.exp_spec a b q).1 hq).total x hx
    exact ⟨y,hy,q,x,rfl,he⟩
  · rintro z y w hz _ _ ⟨q,x,rfl,hxy⟩ ⟨q',x',he,hxw⟩
    obtain ⟨rfl,rfl⟩ := M.pair_inj he
    have hq := ((M.mem_prod _ _ _ _).1 hz).1
    exact ((M.exp_spec a b q).1 hq).single x y w hxy hxw
  · intro q x y hq hx
    rw [M.edge_spec hg]
    constructor
    · rintro ⟨_,_,q',x',he,hxy⟩
      obtain ⟨rfl,rfl⟩ := M.pair_inj he
      exact hxy
    · intro he
      exact ⟨(M.mem_prod _ _ _ _).2 ⟨hq,hx⟩,
        (M.bounds ((M.exp_spec a b q).1 hq) he).2,q,x,rfl,he⟩

/-- Currying: a section is named by its unique recovered graph. -/
theorem curry_exists {a b c : U} (f : M.Hom (M.prod c a) b) :
    ∃ t : M.Hom c (M.exp a b), ∀ z q, M.Edge t.code z q ↔
      M.E z c ∧ M.E q (M.exp a b) ∧
        ∀ x y, M.Edge q x y ↔ M.Edge f.code (M.pair z x) y := by
  let φ : Formula U := .all 3 (.all 4 (.iff (.mem (pairT (v 3) (v 4)) (v 2))
    (edgeF f.code (pairT (v 1) (v 3)) (v 4))))
  obtain ⟨g,hg⟩ := M.graph c (M.exp a b) φ
    (fun z q => ∀ x y, M.Edge q x y ↔ M.Edge f.code (M.pair z x) y) (by
      intro ρ; simp [φ,Formula.eval,Term.eval,Edge,put])
  refine ⟨⟨g,M.map_of_spec hg ?_ ?_⟩,fun z q => M.edge_spec hg z q⟩
  · intro z hz
    let ψ : Formula U := edgeF f.code (pairT (k z) (v 1)) (v 2)
    obtain ⟨r,hr⟩ := M.graph a b ψ (fun x y => M.Edge f.code (M.pair z x) y) (by intro ρ; rfl)
    have hm : M.MapOn a b r := M.map_of_spec hr (by
      intro x hx
      exact f.valid.total _ ((M.mem_prod c a z x).2 ⟨hz,hx⟩)) (by
      intro x y w _ _ _ h k; exact f.valid.single _ _ _ h k)
    refine ⟨r,(M.exp_spec a b r).2 hm,?_⟩
    intro x y; rw [M.edge_spec hr]
    constructor
    · exact fun h => h.2.2
    · intro h
      obtain ⟨hza,hy⟩ := M.bounds f.valid h
      exact ⟨((M.mem_prod c a z x).1 hza).2,hy,h⟩
  · intro z q r _ hq hr h k
    exact M.map_ext ((M.exp_spec a b q).1 hq) ((M.exp_spec a b r).1 hr)
      (fun x y => (h x y).trans (k x y).symm)

theorem curry_unique {a b c : U} (f : M.Hom (M.prod c a) b)
    (t t' : M.Hom c (M.exp a b))
    (h : ∀ z q, M.Edge t.code z q ↔ M.E z c ∧ M.E q (M.exp a b) ∧
      ∀ x y, M.Edge q x y ↔ M.Edge f.code (M.pair z x) y)
    (h' : ∀ z q, M.Edge t'.code z q ↔ M.E z c ∧ M.E q (M.exp a b) ∧
      ∀ x y, M.Edge q x y ↔ M.Edge f.code (M.pair z x) y) : t = t' := by
  apply Hom.ext; intro z q; exact (h z q).trans (h' z q).symm

end Holmes.Recovered
