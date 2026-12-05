import Holmes.Category

/-! Conditional Boffa construction.  The source model is an internal set model,
not Lean's universe of all subsets.  The rank and automorphism assumptions are
isolated explicitly.  Their construction from Con(ZFC) is not asserted here. -/
namespace Holmes
universe u

structure RankData (U : Type u) where
  M : Recovered U
  j : U → U
  inv : U → U
  left : ∀ x, inv (j x) = x
  right : ∀ x, j (inv x) = x
  preserve : ∀ x y, M.E (j x) (j y) ↔ M.E x y
  rank : U
  lower_in : M.E (j rank) rank
  transitive : ∀ x y, M.E x y → M.E y rank → M.E x rank
  empty_in : M.E M.empty rank
  upair_in : ∀ x y, M.E x rank → M.E y rank → M.E (M.upair x y) rank
  union_in : ∀ x, M.E x rank → M.E (M.union x) rank
  power_in : ∀ x, M.E x rank → M.E (M.power x) rank
  subset_in : ∀ a b, M.E a rank → (∀ x, M.E x b → M.E x a) → M.E b rank
  rank_not_self : ¬ M.E rank rank

namespace RankData
variable {U : Type u} (D : RankData U)

abbrev In (x : U) : Prop := D.M.E x D.rank
abbrev lower : U := D.j D.rank

def BSet (a : U) : Prop := ∀ x, D.M.E x a → D.M.E x D.lower
def Bmem (x a : U) : Prop := D.M.E (D.j x) a ∧ D.BSet a

def H (a : U) : Prop := ∃ x, D.In x ∧ a = D.j x

theorem j_inj {a b : U} (h : D.j a = D.j b) : a = b := by
  have he := congrArg D.inv h
  simpa only [D.left] using he

theorem into_lower (x : U) : D.M.E (D.j x) D.lower ↔ D.In x := D.preserve x D.rank

theorem j_in {x : U} (hx : D.In x) : D.In (D.j x) :=
  D.transitive _ _ ((D.into_lower x).2 hx) D.lower_in

theorem bset_in {a : U} (ha : D.BSet a) : D.In a :=
  D.transitive a (D.M.power D.lower) ((D.M.mem_power _ _).2 ha) (D.power_in _ D.lower_in)

theorem bmem_in {x a : U} (h : D.Bmem x a) : D.In x :=
  (D.into_lower x).1 (h.2 _ h.1)

theorem rep_set {a : U} (ha : ∀ x, D.M.E x a → D.In x) : D.BSet (D.j a) := by
  intro x hx
  have he : D.M.E (D.j (D.inv x)) (D.j a) := by simpa only [D.right] using hx
  have h := ha _ ((D.preserve _ _).1 he)
  simpa only [D.right] using (D.into_lower (D.inv x)).2 h

theorem rep_mem {a : U} (ha : ∀ x, D.M.E x a → D.In x) (x : U) :
    D.Bmem x (D.j a) ↔ D.M.E x a := by
  exact ⟨fun h => (D.preserve _ _).1 h.1,fun h => ⟨(D.preserve _ _).2 h,D.rep_set ha⟩⟩

theorem recover {a : U} (ha : D.In a) (x : U) : D.Bmem x (D.j a) ↔ D.M.E x a :=
  D.rep_mem (fun y hy => D.transitive y a hy ha) x

theorem bset_preimage {a : U} (ha : D.BSet a) : ∀ x, D.M.E x (D.inv a) → D.In x := by
  intro x hx
  have he := (D.preserve x (D.inv a)).2 hx
  rw [D.right] at he
  exact (D.into_lower x).1 (ha _ he)

theorem b_ext {a b : U} (ha : D.BSet a) (hb : D.BSet b)
    (he : ∀ x, D.Bmem x a ↔ D.Bmem x b) : a = b := by
  apply D.M.ext
  intro z
  have h := he (D.inv z)
  simpa only [Bmem,D.right,ha,hb,and_true] using h

theorem j_upair (a b : U) : D.j (D.M.upair a b) = D.M.upair (D.j a) (D.j b) := by
  apply D.M.ext
  intro z
  have h : D.M.E z (D.j (D.M.upair a b)) ↔ D.M.E (D.inv z) (D.M.upair a b) := by
    simpa only [D.right] using D.preserve (D.inv z) (D.M.upair a b)
  rw [h,D.M.mem_upair,D.M.mem_upair]
  constructor
  · rintro (h | h)
    · left; simpa only [D.right] using congrArg D.j h
    · right; simpa only [D.right] using congrArg D.j h
  · rintro (h | h)
    · left; simpa only [D.left] using congrArg D.inv h
    · right; simpa only [D.left] using congrArg D.inv h

theorem j_pair (a b : U) : D.j (D.M.pair a b) = D.M.pair (D.j a) (D.j b) := by
  simp only [Recovered.pair,D.j_upair]

def Bupair (x y : U) : U := D.j (D.M.upair x y)
def Bsingle (x : U) : U := D.Bupair x x
def Bpair (x y : U) : U := D.Bupair (D.Bsingle x) (D.Bupair x y)

theorem b_upair_spec {x y : U} (hx : D.In x) (hy : D.In y) :
    D.BSet (D.Bupair x y) ∧ ∀ z, D.Bmem z (D.Bupair x y) ↔ z = x ∨ z = y := by
  have hs : ∀ z, D.M.E z (D.M.upair x y) → D.In z := by
    intro z hz; rcases (D.M.mem_upair _ _ _).1 hz with rfl | rfl
    · exact hx
    · exact hy
  exact ⟨D.rep_set hs,fun z => (D.rep_mem hs z).trans (D.M.mem_upair z x y)⟩

theorem bpair_eq (x y : U) : D.Bpair x y = D.j (D.j (D.M.pair x y)) := by
  simp only [Bpair,Bsingle,Bupair,Recovered.pair,D.j_upair]

theorem pair_in {x y : U} (hx : D.In x) (hy : D.In y) : D.In (D.M.pair x y) :=
  D.upair_in _ _ (D.upair_in _ _ hx hx) (D.upair_in _ _ hx hy)

def encode (r : U) : U := D.j (D.j (D.j r))
def decode (r : U) : U := D.inv (D.inv (D.inv r))
def BEdge (r x y : U) : Prop := D.Bmem (D.Bpair x y) r

theorem decode_encode (r : U) : D.decode (D.encode r) = r := by simp [decode,encode,D.left]
theorem encode_decode (r : U) : D.encode (D.decode r) = r := by simp [decode,encode,D.right]

theorem j_subset_rank {r : U} (hr : ∀ x, D.M.E x r → D.In x) :
    ∀ x, D.M.E x (D.j r) → D.In x := by
  intro x hx
  exact D.transitive _ _ (D.rep_set hr _ hx) D.lower_in

theorem encode_set {r : U} (hr : ∀ x, D.M.E x r → D.In x) : D.BSet (D.encode r) :=
  D.rep_set (D.j_subset_rank (D.j_subset_rank hr))

/-- The exponent three is Holmes's original Kuratowski graph calculation. -/
theorem graph_rep {r : U} (hr : ∀ x, D.M.E x r → D.In x) (x y : U) :
    D.BEdge (D.encode r) x y ↔ D.M.Edge r x y := by
  change D.Bmem (D.Bpair x y) (D.encode r) ↔ D.M.E (D.M.pair x y) r
  rw [Bmem,D.bpair_eq]
  change (D.M.E (D.j (D.j (D.j (D.M.pair x y)))) (D.j (D.j (D.j r))) ∧ D.BSet (D.encode r)) ↔ _
  rw [D.preserve,D.preserve,D.preserve]
  exact ⟨And.left,fun h => ⟨h,D.encode_set hr⟩⟩

structure BMapOn (a b g : U) : Prop where
  sethood : D.BSet g
  clean : ∀ z, D.Bmem z g → ∃ x y, z = D.Bpair x y ∧ D.Bmem x a ∧ D.Bmem y b
  total : ∀ x, D.Bmem x a → ∃ y, D.Bmem y b ∧ D.BEdge g x y
  single : ∀ x y z, D.BEdge g x y → D.BEdge g x z → y = z

theorem map_encode {a b r : U} (ha : D.In a) (hb : D.In b) (hr : D.M.MapOn a b r) :
    D.BMapOn (D.j a) (D.j b) (D.encode r) := by
  have hs : ∀ z, D.M.E z r → D.In z := by
    intro z hz
    obtain ⟨x,y,rfl,hx,hy⟩ := hr.clean z hz
    exact D.pair_in (D.transitive _ _ hx ha) (D.transitive _ _ hy hb)
  constructor
  · exact D.encode_set hs
  · intro z hz
    let w := D.inv (D.inv z)
    have hw : D.j (D.j w) = z := by simp [w,D.right]
    have he : D.M.E w r := by
      have h := hz.1
      rw [← hw] at h
      exact (D.preserve _ _).1 ((D.preserve _ _).1 ((D.preserve _ _).1 h))
    obtain ⟨x,y,hxy,hx,hy⟩ := hr.clean w he
    refine ⟨x,y,?_,(D.recover ha x).2 hx,(D.recover hb y).2 hy⟩
    rw [D.bpair_eq,← hxy,hw]
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := hr.total x ((D.recover ha x).1 hx)
    exact ⟨y,(D.recover hb y).2 hy,(D.graph_rep hs x y).2 hxy⟩
  · intro x y z hy hz
    exact hr.single x y z ((D.graph_rep hs x y).1 hy) ((D.graph_rep hs x z).1 hz)

theorem decode_edge {g : U} (hg : D.BSet g) (x y : U) :
    D.BEdge g x y ↔ D.M.Edge (D.decode g) x y := by
  change (D.M.E (D.j (D.Bpair x y)) g ∧ D.BSet g) ↔ D.M.E (D.M.pair x y) (D.decode g)
  rw [D.bpair_eq]
  have h : D.M.E (D.j (D.j (D.j (D.M.pair x y)))) g ↔ D.M.E (D.M.pair x y) (D.decode g) := by
    calc
      _ ↔ D.M.E (D.j (D.j (D.j (D.M.pair x y)))) (D.encode (D.decode g)) := by rw [D.encode_decode]
      _ ↔ _ := by
        change D.M.E (D.j (D.j (D.j (D.M.pair x y)))) (D.j (D.j (D.j (D.decode g)))) ↔ _
        rw [D.preserve,D.preserve,D.preserve]
  exact ⟨fun he => h.1 he.1,fun he => ⟨h.2 he,hg⟩⟩

theorem map_decode {a b g : U} (ha : D.In a) (hb : D.In b)
    (hg : D.BMapOn (D.j a) (D.j b) g) : D.M.MapOn a b (D.decode g) := by
  constructor
  · intro w hw
    have hz : D.Bmem (D.j (D.j w)) g := by
      refine ⟨?_,hg.sethood⟩
      have h := (D.preserve _ _).2 ((D.preserve _ _).2 ((D.preserve _ _).2 hw))
      change D.M.E (D.j (D.j (D.j w))) (D.encode (D.decode g)) at h
      simpa only [D.encode_decode] using h
    obtain ⟨x,y,he,hx,hy⟩ := hg.clean _ hz
    rw [D.bpair_eq] at he
    exact ⟨x,y,D.j_inj (D.j_inj he),(D.recover ha x).1 hx,(D.recover hb y).1 hy⟩
  · intro x hx
    obtain ⟨y,hy,he⟩ := hg.total x ((D.recover ha x).2 hx)
    exact ⟨y,(D.recover hb y).1 hy,(D.decode_edge hg.sethood x y).1 he⟩
  · intro x y z hy hz
    exact hg.single x y z ((D.decode_edge hg.sethood x y).2 hy) ((D.decode_edge hg.sethood x z).2 hz)

/-- Subset saturation is proved from rank closure, not postulated here. -/
theorem subset_saturation {a b : U} (ha : D.H a) (hb : D.BSet b)
    (hsub : ∀ x, D.Bmem x b → D.Bmem x a) : D.H b := by
  obtain ⟨x,hx,rfl⟩ := ha
  refine ⟨D.inv b,D.subset_in x (D.inv b) hx ?_,(D.right b).symm⟩
  intro z hz
  apply (D.recover hx z).1
  apply hsub
  have he := (D.preserve z (D.inv b)).2 hz
  rw [D.right] at he
  exact ⟨he,hb⟩

def V : U := D.lower
def O : U := D.j D.lower
def allSets : U := D.j (D.M.power D.lower)

theorem V_spec (x : U) : D.Bmem x D.V ↔ D.In x :=
  ⟨fun h => (D.into_lower x).1 h.1,fun h => ⟨(D.into_lower x).2 h,fun _ h => h⟩⟩

theorem O_obj : D.H D.O := ⟨D.lower,D.lower_in,rfl⟩
theorem O_spec (a : U) : D.Bmem a D.O ↔ D.H a := by
  rw [O,D.recover D.lower_in]
  constructor
  · intro h
    refine ⟨D.inv a,?_,(D.right a).symm⟩
    apply (D.into_lower _).1
    simpa only [D.right] using h
  · rintro ⟨x,hx,rfl⟩; exact (D.into_lower x).2 hx

theorem O_self : D.Bmem D.O D.O := (D.O_spec _).2 D.O_obj

theorem allSets_spec (a : U) : D.Bmem a D.allSets ↔ D.BSet a :=
  (D.recover (D.power_in _ D.lower_in) a).trans (D.M.mem_power _ _)

theorem allSets_obj : D.H D.allSets := ⟨_,D.power_in _ D.lower_in,rfl⟩
theorem every_set_of_sets {a : U} (ha : D.BSet a)
    (h : ∀ x, D.Bmem x a → D.BSet x) : D.H a :=
  D.subset_saturation D.allSets_obj ha (fun x hx => (D.allSets_spec x).2 (h x hx))

theorem all_singletons {x : U} (hx : D.In x) : D.H (D.Bsingle x) :=
  ⟨_,D.upair_in _ _ hx hx,rfl⟩

theorem V_not_obj : ¬ D.H D.V := by
  rintro ⟨x,hx,he⟩
  have h : D.rank = x := D.j_inj he
  rw [← h] at hx
  exact D.rank_not_self hx

/-- An explicit witness to failure of unrestricted ambient union closure. -/
theorem union_O (x : U) : (∃ a, D.Bmem a D.O ∧ D.Bmem x a) ↔ D.Bmem x D.V := by
  constructor
  · rintro ⟨a,_,hx⟩; exact (D.V_spec x).2 (D.bmem_in hx)
  · intro hx
    have h := (D.V_spec x).1 hx
    exact ⟨D.Bsingle x,(D.O_spec _).2 (D.all_singletons h),
      ((D.b_upair_spec h h).2 x).2 (Or.inl rfl)⟩

theorem endomorphism {a : U} (ha : D.BSet a) (y : U) :
    D.Bmem y (D.j a) ↔ ∃ x, D.Bmem x a ∧ y = D.j x := by
  rw [D.recover (D.bset_in ha)]
  constructor
  · intro hy
    exact ⟨D.inv y,⟨by simpa only [D.right] using hy,ha⟩,(D.right y).symm⟩
  · rintro ⟨x,hx,rfl⟩; exact hx.1

/-- Full membership specification for the singleton-to-image graph. -/
theorem endomorphism_graph_full : ∃ S, D.BSet S ∧
    ∀ z, D.Bmem z S ↔ ∃ x, D.In x ∧ z = D.Bpair (D.Bsingle x) (D.j x) := by
  let φ : Formula U := .all 3 (.iff (.mem (v 3) (v 1)) (.eq (v 3) (v 2)))
  obtain ⟨r,hr⟩ := D.M.graph D.rank D.lower φ (fun u y => u = D.M.single y) (by
    intro ρ
    simp [φ,Formula.eval,Term.eval,put]
    constructor
    · intro h; apply D.M.ext; intro z; exact (h z).trans (D.M.mem_single z (ρ 2)).symm
    · intro h; rw [h]; exact fun z => D.M.mem_single z (ρ 2))
  have hs : ∀ z, D.M.E z r → D.In z := by
    intro z hz
    obtain ⟨u,y,rfl,hu,hy,_⟩ := (hr z).1 hz
    exact D.pair_in hu (D.transitive _ _ hy D.lower_in)
  have edges : ∀ u y, D.BEdge (D.encode r) u y ↔
      ∃ x, D.In x ∧ u = D.Bsingle x ∧ y = D.j x := by
    intro u y
    rw [D.graph_rep hs,D.M.edge_spec hr]
    constructor
    · rintro ⟨hu,hy,he⟩
      refine ⟨D.inv y,?_,?_,(D.right y).symm⟩
      · apply (D.into_lower _).1; simpa only [D.right] using hy
      · rw [Bsingle,Bupair,D.j_upair,D.right]; exact he
    · rintro ⟨x,hx,rfl,rfl⟩
      refine ⟨D.bset_in ((D.b_upair_spec hx hx).1),(D.into_lower x).2 hx,?_⟩
      simp only [Bsingle,Bupair,Recovered.single,D.j_upair]

  refine ⟨D.encode r, D.encode_set hs, fun z => ?_⟩
  constructor
  · intro hz
    let w := D.inv (D.inv z)
    have hw : D.j (D.j w) = z := by simp [w, D.right]
    have he := hz.1
    rw [← hw] at he
    have hwr : D.M.E w r :=
      (D.preserve _ _).1 ((D.preserve _ _).1 ((D.preserve _ _).1 he))
    obtain ⟨u,y,hpair,_,_,_⟩ := (hr w).1 hwr
    have hzpair : z = D.Bpair u y := by rw [D.bpair_eq, ← hpair, hw]
    have hedge : D.BEdge (D.encode r) u y := by
      change D.Bmem (D.Bpair u y) (D.encode r)
      rwa [← hzpair]
    obtain ⟨x,hx,hu,hy⟩ := (edges u y).1 hedge
    exact ⟨x,hx,by rw [hzpair,hu,hy]⟩
  · rintro ⟨x,hx,rfl⟩
    exact (edges _ _).2 ⟨x,hx,rfl,rfl⟩

theorem Bpair_inj {a b c d : U} (h : D.Bpair a b = D.Bpair c d) :
    a = c ∧ b = d := by
  simp only [D.bpair_eq] at h
  exact D.M.pair_inj (D.j_inj (D.j_inj h))

theorem endomorphism_graph : ∃ S, D.BSet S ∧
    ∀ u y, D.BEdge S u y ↔ ∃ x, D.In x ∧ u = D.Bsingle x ∧ y = D.j x := by
  obtain ⟨S,hS,hspec⟩ := D.endomorphism_graph_full
  refine ⟨S,hS,fun u y => ?_⟩
  change D.Bmem (D.Bpair u y) S ↔ _
  rw [hspec]
  exact ⟨fun ⟨x,hx,he⟩ => ⟨x,hx,D.Bpair_inj he⟩,
    fun ⟨x,hx,hu,hy⟩ => ⟨x,hx,by rw [hu,hy]⟩⟩

/-- The singleton collection and the universal powerset use the ambient
    membership relation. Every B-set is a subset of the universal set. -/
def EndomorphismWitness (I S : U) : Prop :=
  D.BSet I ∧
    (∀ u, D.Bmem u I ↔ ∃ x, D.In x ∧ u = D.Bsingle x) ∧
    D.BMapOn I D.allSets S ∧
    (∀ u v y, D.BEdge S u y → D.BEdge S v y → u = v) ∧
    (∀ A C, D.BSet A → D.BEdge S (D.Bsingle A) C → ∀ y,
      D.Bmem y C ↔ ∃ x, D.Bmem x A ∧ D.BEdge S (D.Bsingle x) y)

theorem endomorphism_axiom_with_coordinates : ∃ I S, D.EndomorphismWitness I S ∧
    ∀ u y, D.BEdge S u y ↔ ∃ x, D.In x ∧ u = D.Bsingle x ∧ y = D.j x := by
  obtain ⟨S,hS,hs⟩ := D.endomorphism_graph_full
  let φ : Formula U := .ex 1 (.and (.mem (v 1) (k D.lower))
    (.all 2 (.iff (.mem (v 2) (v 0)) (.eq (v 2) (v 1)))))
  obtain ⟨i,hi⟩ := D.M.separate D.rank φ (fun u => ∃ x, D.M.E x D.lower ∧ u = D.M.single x) (by
    intro ρ
    simp [φ, Formula.eval, Term.eval, put]
    constructor
    · rintro ⟨x,hl,hx⟩
      exact ⟨x,hl,D.M.ext (fun z => (hx z).trans (D.M.mem_single z x).symm)⟩
    · rintro ⟨x,hl,he⟩
      exact ⟨x,hl,fun z => by rw [he]; exact D.M.mem_single z x⟩)
  have hsub : ∀ x, D.M.E x i → D.In x := fun x hx => ((hi x).1 hx).1
  have hI : ∀ u, D.Bmem u (D.j i) ↔ ∃ x, D.In x ∧ u = D.Bsingle x := by
    intro u
    rw [D.rep_mem hsub,hi]
    constructor
    · rintro ⟨_,y,hy,rfl⟩
      refine ⟨D.inv y, (D.into_lower _).1 ?_, ?_⟩
      · simpa only [D.right] using hy
      · simp [Bsingle,Bupair,D.j_upair,Recovered.single,D.right]
    · rintro ⟨x,hx,rfl⟩
      exact ⟨D.bset_in (D.b_upair_spec hx hx).1,D.j x,(D.into_lower x).2 hx,by simp [Bsingle,Bupair,D.j_upair,Recovered.single]⟩
  have edges (u y : U) : D.BEdge S u y ↔
      ∃ x, D.In x ∧ u = D.Bsingle x ∧ y = D.j x := by
    change D.Bmem (D.Bpair u y) S ↔ _
    rw [hs]
    exact ⟨fun ⟨x,hx,he⟩ => ⟨x,hx,D.Bpair_inj he⟩,
      fun ⟨x,hx,hu,hy⟩ => ⟨x,hx,by rw [hu,hy]⟩⟩
  have singletonInj {x y : U} (h : D.Bsingle x = D.Bsingle y) : x = y := by
    have h' := D.j_inj h
    have hx := (D.M.mem_single x x).2 rfl
    change D.M.single x = D.M.single y at h'
    rw [h'] at hx
    exact (D.M.mem_single x y).1 hx
  have imageSet (x : U) (hx : D.In x) : D.Bmem (D.j x) D.allSets :=
    (D.allSets_spec _).2 (D.rep_set (fun _ h => D.transitive _ _ h hx))
  refine ⟨D.j i,S,⟨D.rep_set hsub,hI,⟨hS,?_,?_,?_⟩,?_,?_⟩,edges⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := (hs z).1 hz
    exact ⟨_,_,rfl,(hI _).2 ⟨x,hx,rfl⟩,imageSet x hx⟩
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := (hI u).1 hu
    exact ⟨D.j x,imageSet x hx,(edges _ _).2 ⟨x,hx,rfl,rfl⟩⟩
  · intro u y z hy hz
    obtain ⟨x,_,hu,rfl⟩ := (edges u y).1 hy
    obtain ⟨w,_,hw,rfl⟩ := (edges u z).1 hz
    exact congrArg D.j (singletonInj (hu.symm.trans hw))
  · intro u v y hu hv
    obtain ⟨x,_,rfl,hy⟩ := (edges u y).1 hu
    obtain ⟨w,_,rfl,hw⟩ := (edges v y).1 hv
    exact congrArg D.Bsingle (D.j_inj (hy.symm.trans hw))
  · intro A C hA hC y
    obtain ⟨w,_,hw,hwc⟩ := (edges _ _).1 hC
    rw [hwc, ← singletonInj hw, D.endomorphism hA]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,(edges _ _).2 ⟨x,D.bmem_in hx,rfl,rfl⟩⟩
    · rintro ⟨x,hx,he⟩
      obtain ⟨w,_,hw,hy⟩ := (edges _ _).1 he
      exact ⟨x,hx,hy.trans (congrArg D.j (singletonInj hw)).symm⟩

theorem endomorphism_axiom : ∃ I S, D.EndomorphismWitness I S := by
  obtain ⟨I,S,hs,_⟩ := D.endomorphism_axiom_with_coordinates
  exact ⟨I,S,hs⟩

theorem reconstruction_via_endomorphism : ∃ I S, D.EndomorphismWitness I S ∧
    ∀ x y, D.In y → (D.M.E x y ↔
      ∃ image, D.BEdge S (D.Bsingle y) image ∧ D.Bmem x image) := by
  obtain ⟨I,S,hs,edges⟩ := D.endomorphism_axiom_with_coordinates
  refine ⟨I,S,hs,fun x y hy => ?_⟩
  constructor
  · intro h
    exact ⟨D.j y,(edges _ _).2 ⟨y,hy,rfl,rfl⟩,(D.recover hy x).2 h⟩
  · rintro ⟨image,himage,hmem⟩
    obtain ⟨z,hz,hzy,rfl⟩ := (edges _ _).1 himage
    have he : D.j (D.M.single y) = D.j (D.M.single z) := hzy
    have he' := D.j_inj he
    have hy' := (D.M.mem_single y y).2 rfl
    rw [he'] at hy'
    have eq := (D.M.mem_single y z).1 hy'
    subst z
    exact (D.recover hy x).1 hmem

theorem union_O_not_closed : ¬ ∃ u, D.H u ∧
    ∀ x, D.Bmem x u ↔ ∃ a, D.Bmem a D.O ∧ D.Bmem x a := by
  rintro ⟨u,hu,hmem⟩
  obtain ⟨w,hw,rfl⟩ := hu
  have eq : D.j w = D.V := D.b_ext
    (D.rep_set (fun x hx => D.transitive x w hx hw)) (D.rep_set (fun _ h => h))
    (fun x => (hmem x).trans (D.union_O x))
  exact D.V_not_obj (eq ▸ (show D.H (D.j w) from ⟨w,hw,rfl⟩))

theorem recovered_membership_graph : ∃ r, D.BSet r ∧
    ∀ z, D.Bmem z r ↔
      ∃ x y, D.In x ∧ D.In y ∧ D.M.E x y ∧ z = D.Bpair x y := by
  obtain ⟨q,hq⟩ := D.M.graph D.rank D.rank (.mem (v 1) (v 2)) D.M.E (by
    intro ρ; rfl)
  have hs : ∀ z, D.M.E z q → D.In z := by
    intro z hz
    obtain ⟨x,y,rfl,hx,hy,_⟩ := (hq z).1 hz
    exact D.pair_in hx hy
  refine ⟨D.encode q,D.encode_set hs,fun z => ?_⟩
  constructor
  · intro hz
    let w := D.inv (D.inv z)
    have hw : D.j (D.j w) = z := by simp [w,D.right]
    have he := hz.1
    rw [← hw] at he
    have hwr : D.M.E w q :=
      (D.preserve _ _).1 ((D.preserve _ _).1 ((D.preserve _ _).1 he))
    obtain ⟨x,y,hpair,hx,hy,hxy⟩ := (hq w).1 hwr
    exact ⟨x,y,hx,hy,hxy,by rw [D.bpair_eq,← hpair,hw]⟩
  · rintro ⟨x,y,hx,hy,hxy,rfl⟩
    exact (D.graph_rep hs x y).2 ((D.M.edge_spec hq x y).2 ⟨hx,hy,hxy⟩)

end RankData
end Holmes
