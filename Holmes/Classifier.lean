import Holmes.RankCategory

namespace Holmes.RankData

universe u
variable {U : Type u} (D : RankData U)

abbrev truthValues : D.RankObj :=
  ⟨D.M.omega2,D.upair_in _ _ D.empty_in (D.upair_in _ _ D.empty_in D.empty_in)⟩

def BIsMono {a b : D.RankObj} (f : D.BHom a b) : Prop :=
  ∀ c (g h : D.BHom c a), D.Bcompose g f = D.Bcompose h f → g = h

theorem Binj_of_mono {a b : D.RankObj} (f : D.BHom a b) (mono : D.BIsMono f) :
    D.M.Inj (D.fromBHom f) := by
  let r := D.fromBHom f
  intro x y z hx hy
  obtain ⟨p,hp⟩ := D.M.constant_exists D.one.val a.val x (D.M.bounds r.valid hx).1
  obtain ⟨q,hq⟩ := D.M.constant_exists D.one.val a.val y (D.M.bounds r.valid hy).1
  let p' := D.toBHom (a := D.one) (b := a) p
  let q' := D.toBHom (a := D.one) (b := a) q
  have hp' : D.fromBHom p' = p := D.from_to_hom (a := D.one) (b := a) p
  have hq' : D.fromBHom q' = q := D.from_to_hom (a := D.one) (b := a) q
  have composeConst (v w : U) (k : D.M.Hom D.one.val a.val)
      (hk : ∀ i j, D.M.Edge k.code i j ↔ D.M.E i D.one.val ∧ j = v)
      (he : D.M.Edge r.code v w) (i j : U) :
      D.M.Edge (D.M.comp k r).code i j ↔ D.M.E i D.one.val ∧ j = w := by
    rw [D.M.comp_edge]
    constructor
    · rintro ⟨u,hu,hj⟩
      obtain ⟨hi,rfl⟩ := (hk _ _).1 hu
      exact ⟨hi,r.valid.single _ _ _ hj he⟩
    · rintro ⟨hi,rfl⟩
      exact ⟨v,(hk _ _).2 ⟨hi,rfl⟩,he⟩
  have compEq : D.Bcompose p' f = D.Bcompose q' f := by
    apply D.fromBHom_inj
    rw [D.fromBHom_comp,D.fromBHom_comp,hp',hq']
    apply Recovered.Hom.ext
    intro i j
    exact (composeConst x z p hp hx i j).trans (composeConst y z q hq hy i j).symm
  have eq : p = q := hp'.symm.trans ((congrArg D.fromBHom (mono D.one p' q' compEq)).trans hq')
  have he := (hp D.M.empty x).2 ⟨(D.M.mem_single _ _).2 rfl,rfl⟩
  rw [eq] at he
  exact ((hq _ _).1 he).2

/-- Pullback along truth, expressed using the unique map into the terminal
    object. Thus the only free arrow in a test cone is its map into b. -/
def BTruthPullback {a b : D.RankObj} (m : D.BHom a b)
    (truth : D.BHom D.one D.truthValues) (χ : D.BHom b D.truthValues) : Prop :=
  (∀ t : D.BHom a D.one, D.Bcompose m χ = D.Bcompose t truth) ∧
  ∀ c (h : D.BHom c b) (t : D.BHom c D.one),
    D.Bcompose h χ = D.Bcompose t truth →
    ∃ u : D.BHom c a, D.Bcompose u m = h ∧
      ∀ v : D.BHom c a, D.Bcompose v m = h → v = u

theorem Bclassifier : ∃ truth : D.BHom D.one D.truthValues,
    ∀ a b (m : D.BHom a b), D.BIsMono m →
      ∃ χ : D.BHom b D.truthValues, D.BTruthPullback m truth χ ∧
        ∀ ψ : D.BHom b D.truthValues, D.BTruthPullback m truth ψ → ψ = χ := by
  have htrue : D.M.E D.M.trueVal D.M.omega2 := (D.M.mem_upair _ _ _).2 (Or.inr rfl)
  obtain ⟨truth,htruth⟩ := D.M.constant_exists D.one.val D.M.omega2 D.M.trueVal htrue
  let truth' := D.toBHom (a := D.one) (b := D.truthValues) truth
  have ht' : D.fromBHom truth' = truth := D.from_to_hom (a := D.one) (b := D.truthValues) truth
  have terminalComposite {c : D.RankObj} (t : D.BHom c D.one) (x y : U) :
      D.M.Edge (D.fromBHom (D.Bcompose t truth')).code x y ↔
        D.M.E x c.val ∧ y = D.M.trueVal := by
    rw [D.fromBHom_comp,ht',D.M.comp_edge]
    constructor
    · rintro ⟨w,hw,hy⟩
      exact ⟨(D.M.bounds (D.fromBHom t).valid hw).1,((htruth w y).1 hy).2⟩
    · rintro ⟨hx,rfl⟩
      obtain ⟨w,hw,he⟩ := (D.fromBHom t).valid.total x hx
      exact ⟨w,he,(htruth w D.M.trueVal).2 ⟨hw,rfl⟩⟩
  have cone {b c : D.RankObj} (χ : D.BHom b D.truthValues) (h : D.BHom c b)
      (t : D.BHom c D.one) :
      D.Bcompose h χ = D.Bcompose t truth' ↔
        ∀ x y, D.M.Edge (D.fromBHom h).code x y →
          D.M.Edge (D.fromBHom χ).code y D.M.trueVal := by
    constructor
    · intro eq x y he
      obtain ⟨z,_,hz⟩ := (D.fromBHom χ).valid.total y (D.M.bounds (D.fromBHom h).valid he).2
      have ht := (D.M.comp_edge _ _ x z).2 ⟨y,he,hz⟩
      rw [← D.fromBHom_comp,eq] at ht
      have ez := ((terminalComposite t x z).1 ht).2
      exact ez ▸ hz
    · intro hχ
      apply D.fromBHom_inj
      apply Recovered.Hom.ext
      intro x z
      rw [terminalComposite t,D.fromBHom_comp,D.M.comp_edge]
      constructor
      · rintro ⟨y,hy,hz⟩
        exact ⟨(D.M.bounds (D.fromBHom h).valid hy).1,
          (D.fromBHom χ).valid.single y z D.M.trueVal hz (hχ x y hy)⟩
      · rintro ⟨hx,rfl⟩
        obtain ⟨y,_,hy⟩ := (D.fromBHom h).valid.total x hx
        exact ⟨y,hy,hχ x y hy⟩
  refine ⟨truth',fun a b m mono => ?_⟩
  let r := D.fromBHom m
  have inj := D.Binj_of_mono m mono
  let φ : Formula U := .ex 1 (edgeF r.code (v 1) (v 0))
  obtain ⟨i,hi⟩ := D.M.separate b.val φ (fun y => ∃ x, D.M.Edge r.code x y) (by
    intro ρ
    simp [φ,Formula.eval,Term.eval,put,Recovered.Edge])
  obtain ⟨χ,hχ,hunique⟩ := D.M.classifier_fiber b.val i
  let χ' := D.toBHom (a := b) (b := D.truthValues) χ
  have hχ' : D.fromBHom χ' = χ := D.from_to_hom (a := b) (b := D.truthValues) χ
  have fiber (y : U) : D.M.Edge (D.fromBHom χ').code y D.M.trueVal ↔
      ∃ x, D.M.Edge r.code x y := by
    rw [hχ',hχ,hi]
    exact ⟨fun h => h.2.2,fun ⟨x,hx⟩ =>
      ⟨(D.M.bounds r.valid hx).2,(D.M.bounds r.valid hx).2,x,hx⟩⟩
  refine ⟨χ',⟨fun t => (cone χ' m t).2 (fun x y he => (fiber y).2 ⟨x,he⟩),?_⟩,?_⟩
  · intro c h t hh
    let g := D.fromBHom h
    have lifts := (cone χ' h t).1 hh
    let ψ : Formula U := .ex 3 (.and (edgeF g.code (v 1) (v 3)) (edgeF r.code (v 2) (v 3)))
    obtain ⟨s,hs⟩ := D.M.graph c.val a.val ψ
      (fun x y => ∃ z, D.M.Edge g.code x z ∧ D.M.Edge r.code y z) (by
        intro ρ
        simp [ψ,Formula.eval,Term.eval,put,Recovered.Edge])
    let u : D.M.Hom c.val a.val := ⟨s,D.M.map_of_spec hs (by
      intro x hx
      obtain ⟨z,_,hz⟩ := g.valid.total x hx
      obtain ⟨y,hy⟩ := (fiber z).1 (lifts x z hz)
      exact ⟨y,(D.M.bounds r.valid hy).1,z,hz,hy⟩) (by
      rintro x y y' _ _ _ ⟨z,hz,hy⟩ ⟨z',hz',hy'⟩
      have eq := g.valid.single x z z' hz hz'
      subst z'
      exact inj y y' z hy hy')⟩
    let u' := D.toBHom (a := c) (b := a) u
    have hu' : D.fromBHom u' = u := D.from_to_hom (a := c) (b := a) u
    have hu : D.Bcompose u' m = h := by
      apply D.fromBHom_inj
      rw [D.fromBHom_comp,hu']
      apply Recovered.Hom.ext
      intro x z
      rw [D.M.comp_edge]
      constructor
      · rintro ⟨y,hy,hz⟩
        obtain ⟨_,_,w,hw,hr⟩ := (D.M.edge_spec hs x y).1 hy
        have eq := r.valid.single y w z hr hz
        exact eq ▸ hw
      · intro hz
        obtain ⟨y,hy⟩ := (fiber z).1 (lifts x z hz)
        exact ⟨y,(D.M.edge_spec hs x y).2
          ⟨(D.M.bounds g.valid hz).1,(D.M.bounds r.valid hy).1,z,hz,hy⟩,hy⟩
    exact ⟨u',hu,fun v hv => mono c v u' (hv.trans hu.symm)⟩
  · intro ψ hp
    have trueFiber (y : U) :
        D.M.Edge (D.fromBHom ψ).code y D.M.trueVal ↔ ∃ x, D.M.Edge r.code x y := by
      constructor
      · intro he
        obtain ⟨p,hp'⟩ := D.M.constant_exists D.one.val b.val y (D.M.bounds (D.fromBHom ψ).valid he).1
        let p' := D.toBHom (a := D.one) (b := b) p
        have ep : D.fromBHom p' = p := D.from_to_hom (a := D.one) (b := b) p
        obtain ⟨t,_⟩ := D.Bterminal D.one
        have hpCone := (cone ψ p' t).2 (by
          intro x z hz
          rw [ep] at hz
          have eq := ((hp' x z).1 hz).2
          exact eq.symm ▸ he)
        obtain ⟨u,hu,_⟩ := hp.2 D.one p' t hpCone
        have hedge := (hp' D.M.empty y).2 ⟨(D.M.mem_single _ _).2 rfl,rfl⟩
        rw [← ep,← hu,D.fromBHom_comp,D.M.comp_edge] at hedge
        obtain ⟨x,_,hx⟩ := hedge
        exact ⟨x,hx⟩
      · rintro ⟨x,hx⟩
        obtain ⟨t,_⟩ := D.Bterminal a
        exact (cone ψ m t).1 (hp.1 t) x y hx
    apply D.fromBHom_inj
    rw [hχ']
    apply hunique
    intro y
    rw [← hχ y,← hχ']
    exact (trueFiber y).trans (fiber y).symm

end Holmes.RankData
