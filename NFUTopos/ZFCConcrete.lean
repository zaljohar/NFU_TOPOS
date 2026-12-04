import NFUTopos.ZFCClosedShift
import NFUTopos.ModelEndpoint

namespace NFUTopos
namespace ZFCConcrete
open ZFNatural ZFFiniteRecursion ZFPowerStages
universe u
variable {W : Type u} {m : W → W → Prop}

noncomputable def pow (h : ZFCAxioms m) (x : W) : W := Classical.choose (h.power x)
theorem pow_spec (h : ZFCAxioms m) (x : W) : IsPower m x (pow h x) := Classical.choose_spec (h.power x)
theorem pow_unique (h : ZFCAxioms m) {x y : W} (hy : IsPower m x y) : y = pow h x :=
  h.extensionality _ _ (fun z => (hy z).trans (pow_spec h x z).symm)

theorem opair_closed (h : ZFCAxioms m) {a x y : W} (ha : Closed m a) (hx : m x a) (hy : m y a) :
    m (opair h x y) a :=
  ha.2.1 _ _ _ (ha.2.1 _ _ _ hx hx (upair_spec h _ _))
    (ha.2.1 _ _ _ hx hy (upair_spec h _ _)) (upair_spec h _ _)

theorem opair_first (h : ZFCAxioms m) {a x y : W} (ha : ZFOrdinal.Transitive m a)
    (hp : m (opair h x y) a) : m x a := by
  have hs : m (upair h x x) (opair h x y) := upair_mem h _ _
  exact ha _ _ (ha _ _ hp hs) (upair_mem h x x)

/-- All parameters below belong to a single model. No extra source-model
    assumptions beyond the closed-shift theorem are intended. -/
structure Data (m : W → W → Prop) where
  zfc : ZFCAxioms m
  j : EMData.MemAutomorphism W m
  O : W
  c : W
  U : W
  B : W
  omega : IsOmega m O
  nonstd_mem : m c O
  nonstd : ∀ n, c ≠ numeral zfc n
  Uclosed : Closed m U
  Bclosed : Closed m B
  Vclosed : Closed m (j.toFun U)
  VB : m (j.toFun U) B
  BU : m B U

namespace Data
variable (d : Data m)
abbrev V : W := d.j.toFun d.U
noncomputable abbrev S : W := pow d.zfc d.V
abbrev El := ZFDefinableCut.Carrier m d.U

theorem VU : m d.V d.U := d.Uclosed.1 _ _ d.BU d.VB
theorem SB : m d.S d.B := d.Bclosed.2.2 _ _ d.VB (pow_spec d.zfc _)
theorem SU : m d.S d.U := d.Uclosed.1 _ _ d.BU d.SB

theorem inv_mem (x y : W) : m (d.j.invFun x) (d.j.invFun y) ↔ m x y := by
  rw [← d.j.mem_iff (d.j.invFun x) (d.j.invFun y), d.j.right_inv, d.j.right_inv]

theorem image_mem (x y : W) : m (d.j.toFun x) y ↔ m x (d.j.invFun y) := by
  rw [← d.j.mem_iff x (d.j.invFun y), d.j.right_inv]

theorem subset_in_carrier {a x : W} (ha : Closed m a) (hsub : ZFOrdinal.Subset m x a)
    (hpa : m (pow d.zfc a) d.U) : m x d.U :=
  d.Uclosed.1 _ _ hpa ((pow_spec d.zfc a x).mpr hsub)

noncomputable def tag (x : W) : W := opair d.zfc d.V x
noncomputable def pairVal (x y : W) : W := d.tag (opair d.zfc x y)

theorem tag_in {a x : W} (ha : Closed m a) (hv : m d.V a) (hx : m x a) : m (d.tag x) a :=
  opair_closed d.zfc ha hv hx

theorem pair_in {a x y : W} (ha : Closed m a) (hv : m d.V a) (hx : m x a) (hy : m y a) :
    m (d.pairVal x y) a := d.tag_in ha hv (opair_closed d.zfc ha hx hy)

theorem tag_not_set (x : W) : ¬ m (d.tag x) d.S := by
  intro hx
  have hs : ZFOrdinal.Subset m (d.tag x) d.V := (pow_spec d.zfc _ _).mp hx
  have hsingle : m (upair d.zfc d.V d.V) d.V := hs _ (upair_mem d.zfc _ _)
  exact no_self_mem d.zfc d.V (d.Vclosed.1 _ _ hsingle (upair_mem d.zfc _ _))

noncomputable def code (x : d.El) : d.El := ⟨d.tag x.val,d.tag_in d.Uclosed d.VU x.property⟩
noncomputable def pair (x y : d.El) : d.El := ⟨d.pairVal x.val y.val,d.pair_in d.Uclosed d.VU x.property y.property⟩
noncomputable def signature : Signature d.El where
  isSet a := m a.val d.S
  mem x a := m a.val d.S ∧ m (d.j.toFun x.val) a.val
  pair := d.pair

noncomputable def cut : RankCut d.El (ZFDefinableCut.Carrier m d.O) :=
  powersetRankCut d.zfc d.omega d.nonstd_mem d.nonstd d.Bclosed.1

noncomputable def stageSet (n : Nat) : W := Nat.rec d.B (fun _ x => pow d.zfc x) n

theorem stage_value (n : Nat) : Value (powersetStep d.zfc) (zero d.zfc) d.B (numeral d.zfc n) (d.stageSet n) := by
  induction n with
  | zero => exact value_zero d.zfc (powersetStep d.zfc) d.B
  | succ n ih =>
    exact value_next d.zfc (powersetStep d.zfc) d.omega
      (numeral_in_inductive d.zfc d.omega.1 n) ih (pow_spec d.zfc _)

theorem stage_iff (n : Nat) (x : d.El) : d.cut.stage (d.cut.std n) x ↔ m x.val (d.stageSet n) := by
  have he : d.cut.stage (d.cut.std n) x ↔ StageMember d.zfc d.B (numeral d.zfc n) x.val := by
    simp [cut,powersetRankCut,ZFDefinableCut.toRankCut,ZFDefinableCut.Stage,StageMember,update]
  rw [he]
  constructor
  · rintro ⟨y,hy,hxy⟩
    obtain ⟨z,_,hu⟩ := value_exists_unique d.zfc (powersetStep d.zfc) d.omega d.B _
      (numeral_in_inductive d.zfc d.omega.1 n)
    exact ((hu y hy).trans (hu _ (d.stage_value n)).symm) ▸ hxy
  · intro hx; exact ⟨_,d.stage_value n,hx⟩

theorem stage_trans (n : Nat) : ZFOrdinal.Transitive m (d.stageSet n) :=
  power_iterates_transitive d.zfc d.omega d.Bclosed.1 _
    (numeral_in_inductive d.zfc d.omega.1 n) _ (d.stage_value n)

theorem stage_in_U (n : Nat) : m (d.stageSet n) d.U :=
  iterates_in_closed d.zfc d.omega d.Uclosed d.BU _
    (numeral_in_inductive d.zfc d.omega.1 n) _ (d.stage_value n)

theorem stage_step (n : Nat) {x : W} (hx : m x (d.stageSet n)) : m x (d.stageSet (n+1)) :=
  subset_power (d.stage_trans n) (pow_spec d.zfc _) x hx

theorem stage_mono_std {n k : Nat} (hn : n ≤ k) {x : W} (hx : m x (d.stageSet n)) : m x (d.stageSet k) := by
  induction k with
  | zero =>
    have e : n = 0 := by omega
    simpa [e] using hx
  | succ k ih =>
    by_cases e : n = k+1
    · simpa [e] using hx
    · exact d.stage_step k (ih (by omega))

theorem tag_stage (n : Nat) {x : W} (hx : m x (d.stageSet n)) : m (d.tag x) (d.stageSet (n+2)) := by
  have hv := d.stage_mono_std (n := 0) (k := n) (Nat.zero_le n) d.VB
  have pair_step (a b : W) (ha : m a (d.stageSet n)) (hb : m b (d.stageSet n)) :
      m (upair d.zfc a b) (d.stageSet (n+1)) :=
    (pow_spec d.zfc _ _).mpr (fun z hz => ((upair_spec d.zfc a b z).mp hz).elim
      (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb))
  apply (pow_spec d.zfc _ _).mpr
  intro z hz
  rcases (upair_spec d.zfc _ _ z).mp hz with e | e
  · exact e.symm ▸ pair_step _ _ hv hv
  · exact e.symm ▸ pair_step _ _ hv hx

theorem pair_stage (n : Nat) {x y : W} (hx : m x (d.stageSet n)) (hy : m y (d.stageSet n)) :
    m (d.pairVal x y) (d.stageSet (n+4)) := by
  have hi : m (opair d.zfc x y) (d.stageSet (n+2)) := by
    apply (pow_spec d.zfc _ _).mpr
    intro z hz
    rcases (upair_spec d.zfc _ _ z).mp hz with e | e
    · subst z
      exact (pow_spec d.zfc _ _).mpr (fun w hw => ((upair_spec d.zfc x x w).mp hw).elim
        (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hx))
    · subst z
      exact (pow_spec d.zfc _ _).mpr (fun w hw => ((upair_spec d.zfc x y w).mp hw).elim
        (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy))
  exact d.tag_stage (n+2) hi

/-- Exact internal extension and NFU set representation. -/
theorem represent (X : d.El → Prop) : d.cut.internal X ↔
    ∃ a, d.signature.isSet a ∧ ∀ x, d.signature.mem x a ↔ X x := by
  constructor
  · rintro ⟨b,hb⟩
    have hs : m (d.j.toFun b) d.S := by
      apply (pow_spec d.zfc _ _).mpr
      intro z hz
      obtain ⟨x,hx,hX⟩ := (hb (d.j.invFun z)).mp ((d.j.mem_iff _ _).mp (by simpa [d.j.right_inv] using hz))
      have hmem : m (d.j.invFun z) d.U := hx ▸ x.property
      have hm := (d.j.mem_iff _ _).mpr hmem
      simpa [d.j.right_inv] using hm
    let a : d.El := ⟨d.j.toFun b,d.Uclosed.1 _ _ d.SU hs⟩
    refine ⟨a,hs,?_⟩
    intro x
    change (m a.val d.S ∧ m (d.j.toFun x.val) a.val) ↔ X x
    constructor
    · intro h
      obtain ⟨y,hy,hY⟩ := (hb x.val).mp ((d.j.mem_iff _ _).mp h.2)
      exact (Subtype.ext hy : y = x) ▸ hY
    · intro h; exact ⟨hs,(d.j.mem_iff _ _).mpr ((hb x.val).mpr ⟨x,rfl,h⟩)⟩
  · rintro ⟨a,ha,hX⟩
    refine ⟨d.j.invFun a.val,?_⟩
    intro x
    constructor
    · intro hx
      have hjx := (d.image_mem x a.val).mpr hx
      have hxU : m x d.U := (d.j.mem_iff _ _).mp ((pow_spec d.zfc _ _).mp ha _ hjx)
      exact ⟨⟨x,hxU⟩,rfl,(hX _).mp ⟨ha,hjx⟩⟩
    · rintro ⟨z,rfl,hz⟩
      exact (d.image_mem _ _).mp ((hX z).mpr hz).2

/-- Any first-order definable trace on U is an exact internal subset. -/
theorem internal_sep (p : ZFFormula) (v : Nat → W) (i : Nat) :
    d.cut.internal (fun x => p.eval m (update v i x.val)) := by
  obtain ⟨a,ha⟩ := d.zfc.separation p v i d.U
  refine ⟨a,?_⟩
  intro x
  constructor
  · intro hx; exact ⟨⟨x,((ha x).mp hx).1⟩,rfl,((ha x).mp hx).2⟩
  · rintro ⟨z,rfl,hz⟩; exact (ha _).mpr ⟨z.property,hz⟩


/-- A definable subset, expressed with slot zero as the free argument. -/
theorem internal_of_formula (X : d.El → Prop) (p : ZFFormula) (v : Nat → W)
    (hp : ∀ x : d.El, p.eval m (update v 0 x.val) ↔ X x) : d.cut.internal X := by
  have e : (fun x : d.El => p.eval m (update v 0 x.val)) = X :=
    funext (fun x => propext (hp x))
  rw [← e]
  exact d.internal_sep p v 0

theorem exact_trace (X : d.El → Prop) {b : W}
    (hb : ∀ z, m z b ↔ ∃ x : d.El, x.val = z ∧ X x) (x : d.El) : m x.val b ↔ X x := by
  constructor
  · intro h; obtain ⟨y,hy,hY⟩ := (hb _).mp h
    exact (Subtype.ext hy : y = x) ▸ hY
  · intro h; exact (hb _).mpr ⟨x,rfl,h⟩

/-- First-order formula for a tagged pair, with a fresh local variable. -/
def taggedPairCode (a b marker z : Nat) : ZFFormula :=
  let k := max (max (max a b) marker) z + 1
  .ex k ((opairCode a b k).conj (opairCode marker k z))

theorem eval_opair_eq (h : ZFCAxioms m) (v : Nat → W) (a b z : Nat) :
    (opairCode a b z).eval m v ↔ v z = opair h (v a) (v b) := by
  rw [eval_opairCode]
  exact ⟨opair_unique h,fun e => e.symm ▸ opair_spec h _ _⟩

theorem eval_taggedPair (h : ZFCAxioms m) (v : Nat → W) (a b marker z : Nat) :
    (taggedPairCode a b marker z).eval m v ↔ v z = opair h (v marker) (opair h (v a) (v b)) := by
  let k := max (max (max a b) marker) z + 1
  have ha : a ≠ k := by dsimp [k]; omega
  have hb : b ≠ k := by dsimp [k]; omega
  have hm : marker ≠ k := by dsimp [k]; omega
  have hz : z ≠ k := by dsimp [k]; omega
  change (ZFFormula.ex k ((opairCode a b k).conj (opairCode marker k z))).eval m v ↔ _
  simp only [ZFFormula.eval_ex,ZFFormula.eval_conj,eval_opair_eq h,update,ha,hb,hm,hz,if_false,if_true]
  exact ⟨fun ⟨x,e,hx⟩ => e ▸ hx,fun e => ⟨_,rfl,e⟩⟩

def graphCode : ZFFormula := .ex 3 (.ex 4
  ((.mem 3 1 : ZFFormula).conj ((opairCode 2 3 4).conj (taggedPairCode 3 4 2 0))))

def productGraphCode : ZFFormula := .ex 4 (.ex 5 (.ex 6 (.ex 7
  ((.mem 4 1 : ZFFormula).conj ((.mem 5 2 : ZFFormula).conj
    ((opairCode 3 4 6).conj ((opairCode 3 5 7).conj (taggedPairCode 6 7 3 0))))))))

def incidenceCode : ZFFormula := .ex 4 (.ex 5
  ((.mem 4 2 : ZFFormula).conj ((.mem 5 1 : ZFFormula).conj
    ((.mem 5 4 : ZFFormula).conj (taggedPairCode 4 5 3 0)))))

theorem graph_internal (X : d.El → Prop) (hX : d.cut.internal X) :
    d.cut.internal (fun z => ∃ x, X x ∧ z = d.pair x (d.code x)) := by
  obtain ⟨b,hb⟩ := hX
  let v : Nat → W := fun i => if i = 1 then b else d.V
  apply d.internal_of_formula _ graphCode v
  intro z
  have he : graphCode.eval m (update v 0 z.val) ↔
      ∃ x y : W, m x b ∧ y = d.tag x ∧ z.val = d.pairVal x y := by
    simp [graphCode,ZFFormula.eval,eval_opair_eq d.zfc,eval_taggedPair d.zfc,v,update,tag,pairVal]
  rw [he]
  constructor
  · rintro ⟨x,y,hx,rfl,hz⟩
    obtain ⟨a,ha,hA⟩ := (hb x).mp hx
    subst x
    exact ⟨a,hA,Subtype.ext hz⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a.val,_,(hb _).mpr ⟨a,rfl,ha⟩,rfl,rfl⟩

theorem product_internal (X Y : d.El → Prop) (hX : d.cut.internal X) (hY : d.cut.internal Y) :
    d.cut.internal (fun z => ∃ x y, X x ∧ Y y ∧ z = d.pair (d.code x) (d.code y)) := by
  obtain ⟨b,hb⟩ := hX
  obtain ⟨c,hc⟩ := hY
  let v : Nat → W := fun i => if i = 1 then b else if i = 2 then c else d.V
  apply d.internal_of_formula _ productGraphCode v
  intro z
  have he : productGraphCode.eval m (update v 0 z.val) ↔
      ∃ x y a e : W, m x b ∧ m y c ∧ a = d.tag x ∧ e = d.tag y ∧ z.val = d.pairVal a e := by
    simp [productGraphCode,ZFFormula.eval,eval_opair_eq d.zfc,eval_taggedPair d.zfc,v,update,tag,pairVal]
  rw [he]
  constructor
  · rintro ⟨x,y,a,e,hx,hy,rfl,rfl,hz⟩
    obtain ⟨x',hx',hX'⟩ := (hb x).mp hx
    obtain ⟨y',hy',hY'⟩ := (hc y).mp hy
    subst x; subst y
    exact ⟨x',y',hX',hY',Subtype.ext hz⟩
  · rintro ⟨x,y,hx,hy,rfl⟩
    exact ⟨x.val,y.val,_,_,(hb _).mpr ⟨x,rfl,hx⟩,(hc _).mpr ⟨y,rfl,hy⟩,rfl,rfl,rfl⟩

theorem incidence_internal (X Y : d.El → Prop) (hX : d.cut.internal X) (hY : d.cut.internal Y) :
    d.cut.internal (fun z => ∃ e a, Y e ∧ X a ∧ m a.val e.val ∧ z = d.pair e a) := by
  obtain ⟨b,hb⟩ := hX
  obtain ⟨c,hc⟩ := hY
  let v : Nat → W := fun i => if i = 1 then b else if i = 2 then c else d.V
  apply d.internal_of_formula _ incidenceCode v
  intro z
  have he : incidenceCode.eval m (update v 0 z.val) ↔
      ∃ e a : W, m e c ∧ m a b ∧ m a e ∧ z.val = d.pairVal e a := by
    simp [incidenceCode,ZFFormula.eval,eval_taggedPair d.zfc,v,update,pairVal,tag]
  rw [he]
  constructor
  · rintro ⟨e,a,he,ha,hm,hz⟩
    obtain ⟨e',he',hY'⟩ := (hc e).mp he
    obtain ⟨a',ha',hX'⟩ := (hb a).mp ha
    subst e; subst a
    exact ⟨e',a',hY',hX',hm,Subtype.ext hz⟩
  · rintro ⟨e,a,hey,ha,hm,rfl⟩
    exact ⟨e.val,a.val,(hc _).mpr ⟨e,rfl,hey⟩,(hb _).mpr ⟨a,rfl,ha⟩,hm,rfl⟩

theorem bounded_subset (X : d.El → Prop) (hX : d.cut.Bounded X) {b : W}
    (hb : ∀ z, m z b ↔ ∃ x : d.El, x.val = z ∧ X x) : ∃ n, ZFOrdinal.Subset m b (d.stageSet n) := by
  obtain ⟨n,hn⟩ := hX
  refine ⟨n,?_⟩
  intro z hz
  obtain ⟨x,rfl,hx⟩ := (hb z).mp hz
  exact (d.stage_iff n x).mp (hn x hx)

theorem ambient_represent (X : d.El → Prop) (hX : d.cut.internal X) (hB : d.cut.Bounded X) :
    ∃ e : d.El, ∀ a : d.El, m a.val e.val ↔ X a := by
  obtain ⟨b,hb⟩ := hX
  obtain ⟨n,hn⟩ := d.bounded_subset X hB hb
  have hbu : m b d.U := d.Uclosed.1 _ _ (d.stage_in_U (n+1)) ((pow_spec d.zfc _ _).mpr hn)
  exact ⟨⟨b,hbu⟩,d.exact_trace X hb⟩

theorem power_bounded (X : d.El → Prop) (hB : d.cut.Bounded X) :
    d.cut.Bounded (fun e => ∀ a : d.El, m a.val e.val → X a) := by
  obtain ⟨n,hn⟩ := hB
  refine ⟨n+1,?_⟩
  intro e he
  apply (d.stage_iff (n+1) e).mpr
  apply (pow_spec d.zfc _ _).mpr
  intro a ha
  have hau : m a d.U := d.Uclosed.1 _ _ e.property ha
  exact (d.stage_iff n ⟨a,hau⟩).mp (hn _ (he ⟨a,hau⟩ ha))

theorem power_internal (X : d.El → Prop) (hX : d.cut.internal X) (hB : d.cut.Bounded X) :
    d.cut.internal (fun e => ∀ a : d.El, m a.val e.val → X a) := by
  obtain ⟨b,hb⟩ := hX
  obtain ⟨n,hn⟩ := d.bounded_subset X hB hb
  refine ⟨pow d.zfc b,?_⟩
  intro z
  constructor
  · intro hz
    have hsub := (pow_spec d.zfc b z).mp hz
    have hzu : m z d.U := d.Uclosed.1 _ _ (d.stage_in_U (n+1))
      ((pow_spec d.zfc _ _).mpr (fun a ha => hn a (hsub a ha)))
    exact ⟨⟨z,hzu⟩,rfl,fun a ha => (d.exact_trace X hb a).mp (hsub _ ha)⟩
  · rintro ⟨e,rfl,he⟩
    apply (pow_spec d.zfc _ _).mpr
    intro a ha
    have hau : m a d.U := d.Uclosed.1 _ _ e.property ha
    exact (d.exact_trace X hb ⟨a,hau⟩).mpr (he ⟨a,hau⟩ ha)

theorem code_closed (x : d.El) (hx : d.cut.domain x) : d.cut.domain (d.code x) := by
  obtain ⟨n,hn⟩ := hx
  exact ⟨n+2,(d.stage_iff (n+2) _).mpr (d.tag_stage n ((d.stage_iff n x).mp hn))⟩

theorem pair_closed (x y : d.El) (hx : d.cut.domain x) (hy : d.cut.domain y) : d.cut.domain (d.pair x y) := by
  obtain ⟨n,hn⟩ := hx
  obtain ⟨k,hk⟩ := hy
  exact ⟨max n k + 4,(d.stage_iff _ _).mpr (d.pair_stage (max n k)
    (d.stage_mono_std (Nat.le_max_left n k) ((d.stage_iff n x).mp hn))
    (d.stage_mono_std (Nat.le_max_right n k) ((d.stage_iff k y).mp hk)))⟩

/-- Concrete same-model instance: no new mathematical assumptions. -/
noncomputable def presentation : Presentation d.signature d.cut where
  represent := d.represent
  set_in_domain x hx := ⟨0,(d.stage_iff 0 x).mpr (d.Bclosed.1 _ _ d.SB hx)⟩
  all_pairs_empty x y := fun z hz => d.tag_not_set _ hz.1
  pair_injective a b c e h := by
    have he := congrArg Subtype.val h
    have hi := opair_inj d.zfc (opair_inj d.zfc he).2
    exact ⟨Subtype.ext hi.1,Subtype.ext hi.2⟩
  code := d.code
  code_injective x y h := by
    have he : d.tag x.val = d.tag y.val := congrArg Subtype.val h
    exact Subtype.ext (opair_inj d.zfc he).2
  code_empty x := fun z hz => d.tag_not_set _ hz.1
  code_closed := d.code_closed
  pair_closed := d.pair_closed
  graph_internal := d.graph_internal
  coded_product_internal := d.product_internal
  ambientMem a b := m a.val b.val
  ambient_ext e f h := by
    apply Subtype.ext
    apply d.zfc.extensionality
    intro a
    constructor
    · intro ha; exact (h ⟨a,d.Uclosed.1 _ _ e.property ha⟩).mp ha
    · intro ha; exact (h ⟨a,d.Uclosed.1 _ _ f.property ha⟩).mpr ha
  ambient_represent := d.ambient_represent
  power_internal := d.power_internal
  power_bounded := d.power_bounded
  incidence_internal := d.incidence_internal

theorem nonempty : Nonempty d.El := ⟨⟨d.B,d.BU⟩⟩
theorem sethood (x a : d.El) : d.signature.mem x a → d.signature.isSet a := And.left

theorem extensionality (a b : d.El) (ha : d.signature.isSet a) (hb : d.signature.isSet b)
    (h : ∀ x, d.signature.mem x a ↔ d.signature.mem x b) : a = b := by
  apply Subtype.ext
  apply d.zfc.extensionality
  intro z
  constructor
  · intro hz
    have hzV := (pow_spec d.zfc _ _).mp ha z hz
    let x : d.El := ⟨d.j.invFun z,(d.j.mem_iff _ _).mp (by simpa [d.j.right_inv] using hzV)⟩
    have hh : d.signature.mem x a := ⟨ha,by simpa [x,d.j.right_inv] using hz⟩
    simpa [x,d.j.right_inv] using ((h x).mp hh).2
  · intro hz
    have hzV := (pow_spec d.zfc _ _).mp hb z hz
    let x : d.El := ⟨d.j.invFun z,(d.j.mem_iff _ _).mp (by simpa [d.j.right_inv] using hzV)⟩
    have hh : d.signature.mem x b := ⟨hb,by simpa [x,d.j.right_inv] using hz⟩
    simpa [x,d.j.right_inv] using ((h x).mpr hh).2

/-- Obtain the actual parameters from the preceding closed-carrier theorem. -/
theorem exists_data (h : HasZFCModel) : ∃ W : Type, ∃ m : W → W → Prop, Nonempty (Data m) := by
  obtain ⟨W,m,hZ,j,O,c,U,B,hO,hc,hns,_,hU,hV,hB,hVB,hBU⟩ := exists_closed_shift h
  exact ⟨W,m,⟨⟨hZ,j,O,c,U,B,hO,hc,hns,hU,hB,hV,hVB,hBU⟩⟩⟩

end Data
end ZFCConcrete
end NFUTopos
