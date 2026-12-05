import Holmes.ReferenceReconstructionTransfer

/-! Explicit interpretation of TARGET-v1's separate reconstructed finite
operations assertion. In the reconstructed membership language (on the same
ambient carrier), require empty set, unordered pairing, union, powerset,
Cartesian product and the set of all represented function graphs. Singletons
and Kuratowski pairs are instances/iterations of unordered pairing. The same
S is used to recover the membership relation and to represent each result as
a category object. This is a proposed precise reading of the English clause;
independent specification review is still required. -/
namespace Holmes.ReferenceTargetSyntax
local infixr:35 " ⋏ " => andF
local infixr:34 " ⋎ " => orF
local infixr:30 " ⟹ " => impF
local infixr:25 " ⟺ " => iffF

def REmpty (s a : Nat) : Form := allF fun x => negF (RecMem s x a)
def RUPair (s a b p : Nat) : Form := allF fun x => RecMem s x p ⟺ (eqF x a ⋎ eqF x b)
def RPair (s a b p : Nat) : Form := exF fun x => exF fun y => RUPair s a a x ⋏ RUPair s a b y ⋏ RUPair s x y p
def REdge (s g a b : Nat) : Form := exF fun p => RPair s a b p ⋏ RecMem s p g
def RSub (s a b : Nat) : Form := allF fun x => RecMem s x a ⟹ RecMem s x b
def RUnion (s a u : Nat) : Form := allF fun x => RecMem s x u ⟺ exF (fun b => RecMem s b a ⋏ RecMem s x b)
def RPower (s a p : Nat) : Form := allF fun x => RecMem s x p ⟺ RSub s x a
def RProd (s a b p : Nat) : Form := allF fun z => RecMem s z p ⟺ exF (fun x => exF (fun y =>
  RecMem s x a ⋏ RecMem s y b ⋏ RPair s x y z))
def RMap (s a b g : Nat) : Form :=
  allF (fun p => RecMem s p g ⟹ exF (fun x => exF (fun y => RecMem s x a ⋏ RecMem s y b ⋏ RPair s x y p))) ⋏
  allF (fun x => RecMem s x a ⟹ exF (fun y => RecMem s y b ⋏ REdge s g x y ⋏
    allF (fun z => REdge s g x z ⟹ eqF z y)))
def RExp (s a b e : Nat) : Form := allF fun g => RecMem s g e ⟺ RMap s a b g

def RFiniteOps (s : Nat) : Form :=
  exF (fun e => REmpty s e) ⋏
  allF (fun a => allF (fun b => exF (fun p => RUPair s a b p))) ⋏
  allF (fun a => exF (fun u => RUnion s a u)) ⋏
  allF (fun a => exF (fun p => RPower s a p)) ⋏
  allF (fun a => allF (fun b => exF (fun p => RProd s a b p))) ⋏
  allF (fun a => allF (fun b => exF (fun e => RExp s a b e)))

end Holmes.ReferenceTargetSyntax

namespace Holmes.RankData
open Holmes.ReferenceTargetSyntax
open Holmes.ModelTheory.ZCSourceSyntax.Relational
universe u
variable {U : Type u} (D : RankData U)

def ARec (s x y : D.A) : Prop := ∃ u v : D.A,
  u.val = D.Bsingle y.val ∧ D.AEdge s u v ∧ D.Bmem x.val v.val

theorem reference_rec_raw (ρ : Val D.A) (s x y n : Nat)
    (hs : s < n) (hx : x < n) (hy : y < n) :
    D.RefEval ρ (RecMem s x y n) ↔ D.ARec (ρ s) (ρ x) (ρ y) := by
  simp (disch := omega) only [RecMem,ARec,AEdge,exF,andF,memF,eval_ex,eval_conj,
    D.reference_single,D.reference_edge,eval,ambientMember,put_here,put_elsewhere]

theorem arec_iff {s : D.A} (hs : D.CoordinateWitness s) (x y : D.A) :
    D.ARec s x y ↔ D.M.E x.val y.val := by
  constructor
  · rintro ⟨u,v,hu,he,hx⟩
    obtain ⟨w,hw,hu',hv⟩ := (hs u.val v.val).1 he
    have hw' : w = y.val := D.single_injective hw y.property (hu'.symm.trans hu)
    rw [hw'] at hv
    rw [hv] at hx
    exact (D.recover y.property x.val).1 hx
  · intro h
    exact ⟨D.ambientUPair y y,D.ambientOfRank y,rfl,(hs _ _).2 ⟨y.val,y.property,rfl,rfl⟩,
      (D.recover y.property x.val).2 h⟩

/-- The raw recovered predicates are interpreted on the same subtype as NFU,
not on the whole source model. -/
def ARUPair (s a b p : D.A) : Prop := ∀ x : D.A, D.ARec s x p ↔ x = a ∨ x = b
def ARPair (s a b p : D.A) : Prop := ∃ x y : D.A,
  D.ARUPair s a a x ∧ D.ARUPair s a b y ∧ D.ARUPair s x y p
def AREdge (s g a b : D.A) : Prop := ∃ p : D.A, D.ARPair s a b p ∧ D.ARec s p g
def ARSub (s a b : D.A) : Prop := ∀ x : D.A, D.ARec s x a → D.ARec s x b
def ARMap (s a b g : D.A) : Prop :=
  (∀ p : D.A, D.ARec s p g → ∃ x y : D.A, D.ARec s x a ∧ D.ARec s y b ∧ D.ARPair s x y p) ∧
  ∀ x : D.A, D.ARec s x a → ∃ y : D.A, D.ARec s y b ∧ D.AREdge s g x y ∧
    ∀ z : D.A, D.AREdge s g x z → z = y

theorem arupair_iff {s : D.A} (hs : D.CoordinateWitness s) (a b p : D.A) :
    D.ARUPair s a b p ↔ p.val = D.M.upair a.val b.val := by
  constructor
  · intro h
    apply D.M.ext
    intro x
    rw [D.M.mem_upair]
    constructor
    · intro hx
      let X : D.A := ⟨x,D.transitive _ _ hx p.property⟩
      exact ((h X).1 ((D.arec_iff hs X p).2 hx)).elim
        (Or.inl ∘ congrArg Subtype.val) (Or.inr ∘ congrArg Subtype.val)
    · intro hx
      have hi : D.In x := hx.elim (fun e => e.symm ▸ a.property) (fun e => e.symm ▸ b.property)
      let X : D.A := ⟨x,hi⟩
      exact (D.arec_iff hs X p).1 ((h X).2 (hx.elim (fun e => Or.inl (Subtype.ext e)) (fun e => Or.inr (Subtype.ext e))))
  · intro hp x
    rw [D.arec_iff hs,hp,D.M.mem_upair]
    exact ⟨fun h => h.elim (Or.inl ∘ Subtype.ext) (Or.inr ∘ Subtype.ext),
      fun h => h.elim (Or.inl ∘ congrArg Subtype.val) (Or.inr ∘ congrArg Subtype.val)⟩

theorem arpair_iff {s : D.A} (hs : D.CoordinateWitness s) (a b p : D.A) :
    D.ARPair s a b p ↔ p.val = D.M.pair a.val b.val := by
  constructor
  · rintro ⟨x,y,hx,hy,hp⟩
    rw [D.arupair_iff hs] at hx hy hp
    simpa [Recovered.pair,hx,hy] using hp
  · intro hp
    let x : D.A := ⟨D.M.upair a.val a.val,D.upair_in _ _ a.property a.property⟩
    let y : D.A := ⟨D.M.upair a.val b.val,D.upair_in _ _ a.property b.property⟩
    exact ⟨x,y,(D.arupair_iff hs _ _ _).2 rfl,(D.arupair_iff hs _ _ _).2 rfl,
      (D.arupair_iff hs _ _ _).2 hp⟩

theorem aredge_iff {s : D.A} (hs : D.CoordinateWitness s) (g a b : D.A) :
    D.AREdge s g a b ↔ D.M.Edge g.val a.val b.val := by
  constructor
  · rintro ⟨p,hp,he⟩
    have e := (D.arec_iff hs p g).1 he
    rw [(D.arpair_iff hs a b p).1 hp] at e
    exact e
  · intro h
    let p : D.A := ⟨D.M.pair a.val b.val,D.pair_in a.property b.property⟩
    exact ⟨p,(D.arpair_iff hs _ _ _).2 rfl,(D.arec_iff hs p g).2 h⟩

theorem arsub_iff {s : D.A} (hs : D.CoordinateWitness s) (a b : D.A) :
    D.ARSub s a b ↔ ∀ x, D.M.E x a.val → D.M.E x b.val := by
  constructor
  · intro h x hx
    let X : D.A := ⟨x,D.transitive _ _ hx a.property⟩
    exact (D.arec_iff hs X b).1 (h X ((D.arec_iff hs X a).2 hx))
  · intro h x hx
    exact (D.arec_iff hs x b).2 (h x.val ((D.arec_iff hs x a).1 hx))

theorem armap_iff {s : D.A} (hs : D.CoordinateWitness s) (a b g : D.A) :
    D.ARMap s a b g ↔ D.M.MapOn a.val b.val g.val := by
  constructor
  · rintro ⟨hc,ht⟩
    have clean : ∀ p, D.M.E p g.val → ∃ x y, p = D.M.pair x y ∧ D.M.E x a.val ∧ D.M.E y b.val := by
      intro p hp
      let P : D.A := ⟨p,D.transitive _ _ hp g.property⟩
      obtain ⟨x,y,hx,hy,hpair⟩ := hc P ((D.arec_iff hs P g).2 hp)
      exact ⟨x.val,y.val,(D.arpair_iff hs x y P).1 hpair,(D.arec_iff hs x a).1 hx,(D.arec_iff hs y b).1 hy⟩
    have total : ∀ x, D.M.E x a.val → ∃ y, D.M.E y b.val ∧ D.M.Edge g.val x y := by
      intro x hx
      let X : D.A := ⟨x,D.transitive _ _ hx a.property⟩
      obtain ⟨y,hy,he,_⟩ := ht X ((D.arec_iff hs X a).2 hx)
      exact ⟨y.val,(D.arec_iff hs y b).1 hy,(D.aredge_iff hs g X y).1 he⟩
    have bounds (x y : U) (h : D.M.Edge g.val x y) : D.M.E x a.val ∧ D.M.E y b.val := by
      obtain ⟨i,j,hp,hi,hj⟩ := clean _ h
      obtain ⟨rfl,rfl⟩ := D.M.pair_inj hp
      exact ⟨hi,hj⟩
    refine ⟨clean,total,?_⟩
    intro x y z hy hz
    have hxy := bounds x y hy
    have hxz := bounds x z hz
    let X : D.A := ⟨x,D.transitive _ _ hxy.1 a.property⟩
    let Y : D.A := ⟨y,D.transitive _ _ hxy.2 b.property⟩
    let Z : D.A := ⟨z,D.transitive _ _ hxz.2 b.property⟩
    obtain ⟨w,_,_,hu⟩ := ht X ((D.arec_iff hs X a).2 hxy.1)
    exact congrArg Subtype.val ((hu Y ((D.aredge_iff hs g X Y).2 hy)).trans
      (hu Z ((D.aredge_iff hs g X Z).2 hz)).symm)
  · intro h
    constructor
    · intro p hp
      obtain ⟨x,y,he,hx,hy⟩ := h.clean p.val ((D.arec_iff hs p g).1 hp)
      let X : D.A := ⟨x,D.transitive _ _ hx a.property⟩
      let Y : D.A := ⟨y,D.transitive _ _ hy b.property⟩
      exact ⟨X,Y,(D.arec_iff hs X a).2 hx,(D.arec_iff hs Y b).2 hy,(D.arpair_iff hs X Y p).2 he⟩
    · intro x hx
      obtain ⟨y,hy,he⟩ := h.total x.val ((D.arec_iff hs x a).1 hx)
      let Y : D.A := ⟨y,D.transitive _ _ hy b.property⟩
      exact ⟨Y,(D.arec_iff hs Y b).2 hy,(D.aredge_iff hs g x Y).2 he,
        fun z hz => Subtype.ext (h.single _ _ _ ((D.aredge_iff hs g x z).1 hz) he)⟩

/-- The operation existence witnesses are actual source objects within the
moved rank. Their images under the same S are Holmes category objects. -/
def ARFiniteOps (s : D.A) : Prop :=
  (∃ e : D.A, ∀ x : D.A, ¬ D.ARec s x e) ∧
  (∀ a b : D.A, ∃ p : D.A, D.ARUPair s a b p) ∧
  (∀ a : D.A, ∃ u : D.A, ∀ x : D.A, D.ARec s x u ↔ ∃ b : D.A, D.ARec s b a ∧ D.ARec s x b) ∧
  (∀ a : D.A, ∃ p : D.A, ∀ x : D.A, D.ARec s x p ↔ D.ARSub s x a) ∧
  (∀ a b : D.A, ∃ p : D.A, ∀ z : D.A, D.ARec s z p ↔ ∃ x y : D.A,
    D.ARec s x a ∧ D.ARec s y b ∧ D.ARPair s x y z) ∧
  (∀ a b : D.A, ∃ e : D.A, ∀ g : D.A, D.ARec s g e ↔ D.ARMap s a b g)

theorem recovered_finite_ops {s : D.A} (hs : D.CoordinateWitness s) : D.ARFiniteOps s := by
  refine ⟨⟨⟨D.M.empty,D.empty_in⟩,fun x h => D.M.mem_empty _ ((D.arec_iff hs _ _).1 h)⟩,?_,?_,?_,?_,?_⟩
  · intro a b
    exact ⟨⟨D.M.upair a.val b.val,D.upair_in _ _ a.property b.property⟩,(D.arupair_iff hs _ _ _).2 rfl⟩
  · intro a
    let u : D.A := ⟨D.M.union a.val,D.union_in _ a.property⟩
    refine ⟨u,fun x => ?_⟩
    simp only [D.arec_iff hs,u,D.M.mem_union]
    exact ⟨fun ⟨b,hb,hx⟩ => ⟨⟨b,D.transitive _ _ hb a.property⟩,hb,hx⟩,
      fun ⟨b,hb,hx⟩ => ⟨b.val,hb,hx⟩⟩
  · intro a
    let p : D.A := ⟨D.M.power a.val,D.power_in _ a.property⟩
    exact ⟨p,fun x => (D.arec_iff hs x p).trans ((D.M.mem_power _ _).trans (D.arsub_iff hs x a).symm)⟩
  · intro a b
    let p : D.A := ⟨D.M.prod a.val b.val,D.prod_in a.property b.property⟩
    refine ⟨p,fun z => ?_⟩
    simp only [D.arec_iff hs,D.arpair_iff hs,p]
    rw [show D.M.E z.val (D.M.prod a.val b.val) ↔ _ from D.M.prod_spec a.val b.val z.val]
    exact ⟨fun ⟨x,y,hx,hy,he⟩ => ⟨⟨x,D.transitive _ _ hx a.property⟩,⟨y,D.transitive _ _ hy b.property⟩,hx,hy,he⟩,
      fun ⟨x,y,hx,hy,he⟩ => ⟨x.val,y.val,hx,hy,he⟩⟩
  · intro a b
    let e : D.A := ⟨D.M.exp a.val b.val,D.exp_in a.property b.property⟩
    exact ⟨e,fun g => (D.arec_iff hs g e).trans ((D.M.exp_spec _ _ _).trans (D.armap_iff hs a b g).symm)⟩

theorem ref_rupair (ρ : Val D.A) (s a b p n : Nat)
    (hs : s < n) (ha : a < n) (hb : b < n) (hp : p < n) :
    D.RefEval ρ (RUPair s a b p n) ↔ D.ARUPair (ρ s) (ρ a) (ρ b) (ρ p) := by
  simp (disch := omega) only [RUPair, ARUPair, allF, exF, andF, orF, impF, iffF, negF,
    eqF, eval_ex, eval_conj, eval_iff, eval_disj, eval_neg, D.reference_rec_raw, eval, put_here,put_elsewhere]

theorem ref_rpair (ρ : Val D.A) (s a b p n : Nat)
    (hs : s < n) (ha : a < n) (hb : b < n) (hp : p < n) :
    D.RefEval ρ (RPair s a b p n) ↔ D.ARPair (ρ s) (ρ a) (ρ b) (ρ p) := by
  simp (disch := omega) only [RPair, ARPair, allF, exF, andF, orF, impF, iffF, negF,
    eqF, eval_ex, eval_conj, eval_iff, eval_disj, eval_neg, D.ref_rupair, eval, put_here,put_elsewhere]

theorem ref_redge (ρ : Val D.A) (s g a b n : Nat)
    (hs : s < n) (hg : g < n) (ha : a < n) (hb : b < n) :
    D.RefEval ρ (REdge s g a b n) ↔ D.AREdge (ρ s) (ρ g) (ρ a) (ρ b) := by
  simp (disch := omega) only [REdge, AREdge, allF, exF, andF, orF, impF, iffF, negF,
    eqF, eval_ex, eval_conj, eval_iff, eval_disj, eval_neg, D.ref_rpair, D.reference_rec_raw, eval, put_here,put_elsewhere]

theorem ref_rsub (ρ : Val D.A) (s a b n : Nat)
    (hs : s < n) (ha : a < n) (hb : b < n) :
    D.RefEval ρ (RSub s a b n) ↔ D.ARSub (ρ s) (ρ a) (ρ b) := by
  simp (disch := omega) only [RSub, ARSub, allF, exF, andF, orF, impF, iffF, negF,
    eqF, eval_ex, eval_conj, eval_iff, eval_disj, eval_neg, D.reference_rec_raw, eval, put_here,put_elsewhere]

theorem ref_rmap (ρ : Val D.A) (s a b g n : Nat)
    (hs : s < n) (ha : a < n) (hb : b < n) (hg : g < n) :
    D.RefEval ρ (RMap s a b g n) ↔ D.ARMap (ρ s) (ρ a) (ρ b) (ρ g) := by
  simp (disch := omega) only [RMap, ARMap, allF, exF, andF, orF, impF, iffF, negF,
    eqF, eval_ex, eval_conj, eval_iff, eval_disj, eval_neg, D.reference_rec_raw, D.ref_rpair, D.ref_redge, eval, put_here,put_elsewhere]

theorem ref_rfiniteops (ρ : Val D.A) (s n : Nat)
    (hs : s < n) :
    D.RefEval ρ (RFiniteOps s n) ↔ D.ARFiniteOps (ρ s) := by
  simp (disch := omega) only [RFiniteOps, ARFiniteOps, REmpty, RUnion, RPower, RProd, RExp, allF, exF, andF, orF, impF, iffF, negF,
    eqF, eval_ex, eval_conj, eval_iff, eval_disj, eval_neg, D.reference_rec_raw, D.ref_rupair, D.ref_rsub, D.ref_rpair, D.ref_rmap, eval, put_here,put_elsewhere]

end Holmes.RankData
