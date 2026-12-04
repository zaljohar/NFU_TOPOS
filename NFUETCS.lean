import Lean

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-!
  NFU with local F-coding and power representation: the four ETCS additions.
  Semantic, first-order stratified syntax. This is not a relative-consistency proof.
  All object-language sets used below are obtained from the explicit comprehension
  field, not from Lean's unrestricted predicates or its choice operator.
-/
namespace NFUETCS
universe u

structure Lang (U : Type u) where
  mem : U → U → Prop
  isSet : U → Prop
  pair : U → U → U

-- A variable is identified by its type and its numerical name.
-- Parameters are constants, which can always be replaced by fresh free variables.
inductive Term (U : Type u) : Nat → Type u where
  | var {t : Nat} : Nat → Term U t
  | param {t : Nat} : U → Term U t
  | pair {t : Nat} : Term U t → Term U t → Term U t

inductive Formula (U : Type u) : Type u where
  | equal {t : Nat} : Term U t → Term U t → Formula U
  | member {t : Nat} : Term U t → Term U (t+1) → Formula U
  | seth {t : Nat} : Term U t → Formula U
  | bot : Formula U
  | conj : Formula U → Formula U → Formula U
  | disj : Formula U → Formula U → Formula U
  | neg : Formula U → Formula U
  | impl : Formula U → Formula U → Formula U
  | bi : Formula U → Formula U → Formula U
  | existsE : Nat → Nat → Formula U → Formula U
  | forallE : Nat → Nat → Formula U → Formula U

abbrev Val (U : Type u) := Nat → Nat → U

def put {U : Type u} (v : Val U) (t i : Nat) (x : U) : Val U :=
  fun s j => if s = t ∧ j = i then x else v s j

def Term.eval {U : Type u} (L : Lang U) (v : Val U) :
    {t : Nat} → Term U t → U
  | t, .var i => v t i
  | _, .param a => a
  | _, .pair a b => L.pair (eval L v a) (eval L v b)

def Formula.eval {U : Type u} (L : Lang U) (v : Val U) : Formula U → Prop
  | .equal a b => a.eval L v = b.eval L v
  | .member a b => L.mem (a.eval L v) (b.eval L v)
  | .seth a => L.isSet (a.eval L v)
  | .bot => False
  | .conj p q => eval L v p ∧ eval L v q
  | .disj p q => eval L v p ∨ eval L v q
  | .neg p => ¬ eval L v p
  | .impl p q => eval L v p → eval L v q
  | .bi p q => eval L v p ↔ eval L v q
  | .existsE t i p => ∃ x, eval L (put v t i x) p
  | .forallE t i p => ∀ x, eval L (put v t i x) p

structure NFUModel (U : Type u) where
  L : Lang U
  inhabited : Nonempty U
  mem_set : ∀ {x a}, L.mem x a → L.isSet a
  ext : ∀ {a b}, L.isSet a → L.isSet b →
    (∀ x, L.mem x a ↔ L.mem x b) → a = b
  pair_inj : ∀ {a b c d}, L.pair a b = L.pair c d → a = c ∧ b = d
  comp : ∀ (t : Nat) (p : Formula U) (v : Val U),
    ∃ a, L.isSet a ∧ ∀ x, L.mem x a ↔ p.eval L (put v t 0 x)

structure Theory (U : Type u) extends NFUModel U where
  F : U → U → Prop
  empty_pair : ∀ a b, (∀ x, ¬ L.mem x a) → (∀ x, ¬ L.mem x b) →
    ∀ x, ¬ L.mem x (L.pair a b)
  F1 : ∀ {a b c d}, F a b → F c d → (a = c ↔ b = d)
  F2 : ∀ {a b}, F a b → ∀ x, ¬ L.mem x b
  F3 : ∀ {a}, L.isSet a → ∃ b, F a b
  F4 : ∀ {a b c d}, F a b → F c d → ∃ y, F (L.pair b d) y
  LF : ∀ {a}, L.isSet a → (∀ x, L.mem x a → ∃ y, F x y) →
    ∃ g, L.isSet g ∧ ∀ x y, L.mem (L.pair x y) g ↔ L.mem x a ∧ F x y
  PR : ∀ {a}, L.isSet a → (∀ x, L.mem x a → ∃ y, F x y) →
    ∃ e r, L.isSet e ∧ (∀ x, L.mem x e → ∃ y, F x y) ∧ L.isSet r ∧
      (∀ z, L.mem z r → ∃ x y, z = L.pair x y ∧ L.mem x e ∧ L.mem y a) ∧
      ∀ b, L.isSet b → (∀ x, L.mem x b → L.mem x a) →
        ∃ x, (L.mem x e ∧ ∀ y, L.mem y a → (L.mem y b ↔ L.mem (L.pair x y) r)) ∧
          ∀ x', (L.mem x' e ∧ ∀ y, L.mem y a → (L.mem y b ↔ L.mem (L.pair x' y) r)) → x' = x

variable {U : Type u}
namespace Theory
abbrev mem (M : Theory U) := M.L.mem
abbrev isSet (M : Theory U) := M.L.isSet
abbrev pair (M : Theory U) := M.L.pair
noncomputable def valuation (M : Theory U) : Val U := fun _ _ => Classical.choice M.inhabited

-- These are syntax constructors, never arbitrary semantic predicates.
def v (t i : Nat) : Term U t := .var i
def k (t : Nat) (a : U) : Term U t := .param a

def inF (t i : Nat) (a : U) : Formula U := .member (v t i) (k (t+1) a)
def edgeF (t i j : Nat) (g : U) : Formula U :=
  .member (.pair (v t i) (v t j)) (k (t+1) g)
def graphF (t : Nat) (p : Formula U) : Formula U :=
  .existsE t 1 (.existsE t 2 (.conj (.equal (v t 0) (.pair (v t 1) (v t 2))) p))

variable (M : Theory U)

def Spec (a : U) (P : U → Prop) : Prop := M.isSet a ∧ ∀ x, M.mem x a ↔ P x

def GSpec (g : U) (P : U → U → Prop) : Prop :=
  M.Spec g (fun z => ∃ x y, z = M.pair x y ∧ P x y)

def Edge (g x y : U) : Prop := M.mem (M.pair x y) g

def Sub (a b : U) : Prop := ∀ ⦃x⦄, M.mem x a → M.mem x b

def Obj (a : U) : Prop := M.isSet a ∧ ∀ x, M.mem x a → ∃ y, M.F x y

-- The premise is an equivalence with one explicitly stratified formula.
-- It cannot be discharged by merely using a Lean predicate as a formula.
theorem makeSet (t : Nat) (p : Formula U) (P : U → Prop)
    (h : ∀ x, p.eval M.L (put M.valuation t 0 x) ↔ P x) : ∃ a, M.Spec a P := by
  obtain ⟨a, ha, hm⟩ := M.comp t p M.valuation
  exact ⟨a, ha, fun x => (hm x).trans (h x)⟩

theorem makeGraph (t : Nat) (p : Formula U) (P : U → U → Prop)
    (h : ∀ z, (graphF t p).eval M.L (put M.valuation t 0 z) ↔
      ∃ x y, z = M.pair x y ∧ P x y) : ∃ g, M.GSpec g P :=
  M.makeSet t (graphF t p) _ h

-- Simplification of the concrete, typed formulas below.
macro "strat" : tactic => `(tactic| simp [Formula.eval, Term.eval, put, v, k,
  inF, edgeF, graphF, Edge, Sub, mem, isSet, pair])

theorem edge_spec {g : U} {P : U → U → Prop} (h : M.GSpec g P) (x y : U) :
    M.Edge g x y ↔ P x y := by
  constructor
  · intro e
    obtain ⟨a,b,he,hp⟩ := (h.2 (M.pair x y)).mp e
    obtain ⟨rfl,rfl⟩ := M.pair_inj he
    exact hp
  · intro hp
    exact (h.2 (M.pair x y)).mpr ⟨x,y,rfl,hp⟩

theorem sub_obj {a b : U} (hb : M.Obj b) (ha : M.isSet a) (hs : M.Sub a b) : M.Obj a :=
  ⟨ha, fun x hx => hb.2 x (hs hx)⟩

theorem empty_exists : ∃ a, M.Spec a (fun _ => False) := by
  apply M.makeSet 0 .bot
  intro x; strat

theorem singleton_exists (a : U) : ∃ b, M.Spec b (fun x => x = a) := by
  apply M.makeSet 0 (.equal (v 0 0) (k 0 a))
  intro x; strat

theorem two_exists (a b : U) : ∃ c, M.Spec c (fun x => x = a ∨ x = b) := by
  apply M.makeSet 0 (.disj (.equal (v 0 0) (k 0 a)) (.equal (v 0 0) (k 0 b)))
  intro x; strat

theorem all_sets : ∃ a, M.Spec a M.isSet := by
  apply M.makeSet 0 (.seth (v 0 0))
  intro x; strat

theorem distinct : ∃ a b, a ≠ b ∧ M.isSet a ∧ M.isSet b := by
  obtain ⟨a,ha⟩ := M.empty_exists
  obtain ⟨b,hb⟩ := M.singleton_exists a
  refine ⟨a,b,?_,ha.1,hb.1⟩
  intro he
  have h : M.mem a b := (hb.2 a).mpr rfl
  rw [← he] at h
  exact (ha.2 a).mp h

structure MapOn (a b g : U) : Prop where
  set : M.isSet g
  typed : ∀ z, M.mem z g → ∃ x y, z = M.pair x y ∧ M.mem x a ∧ M.mem y b
  total : ∀ x, M.mem x a → ∃ y, M.mem y b ∧ M.Edge g x y
  single : ∀ {x y z}, M.Edge g x y → M.Edge g x z → y = z

theorem bounds {a b g x y : U} (h : M.MapOn a b g) (e : M.Edge g x y) :
    M.mem x a ∧ M.mem y b := by
  obtain ⟨x',y',he,hx,hy⟩ := h.typed _ e
  obtain ⟨rfl,rfl⟩ := M.pair_inj he
  exact ⟨hx,hy⟩

theorem map_of_spec {a b g : U} {P : U → U → Prop} (h : M.GSpec g P)
    (typed : ∀ x y, P x y → M.mem x a ∧ M.mem y b)
    (total : ∀ x, M.mem x a → ∃ y, P x y)
    (single : ∀ x y z, P x y → P x z → y = z) : M.MapOn a b g := by
  refine ⟨h.1,?_,?_,?_⟩
  · intro z hz
    obtain ⟨x,y,he,hp⟩ := (h.2 z).mp hz
    exact ⟨x,y,he,typed x y hp⟩
  · intro x hx
    obtain ⟨y,hy⟩ := total x hx
    exact ⟨y,(typed x y hy).2,(M.edge_spec h x y).mpr hy⟩
  · intro x y z hy hz
    exact single x y z ((M.edge_spec h x y).mp hy) ((M.edge_spec h x z).mp hz)

theorem map_ext {a b g h : U} (hg : M.MapOn a b g) (hh : M.MapOn a b h)
    (he : ∀ x y, M.Edge g x y ↔ M.Edge h x y) : g = h := by
  apply M.ext hg.set hh.set
  intro z
  constructor
  · intro hz
    obtain ⟨x,y,rfl,_,_⟩ := hg.typed z hz
    exact (he x y).mp hz
  · intro hz
    obtain ⟨x,y,rfl,_,_⟩ := hh.typed z hz
    exact (he x y).mpr hz

def Inj (g : U) : Prop := ∀ ⦃x y z⦄, M.Edge g x z → M.Edge g y z → x = y
def Surj (b g : U) : Prop := ∀ y, M.mem y b → ∃ x, M.Edge g x y

def FMapOn (a b g : U) : Prop := M.isSet g ∧
  (∀ z, M.mem z g → ∃ x y p q, z = M.pair p q ∧ M.mem x a ∧ M.mem y b ∧ M.F x p ∧ M.F y q) ∧
  (∀ x, M.mem x a → ∃ y p q, M.mem y b ∧ M.F x p ∧ M.F y q ∧ M.Edge g p q) ∧
  (∀ x y y' p q p' q', M.mem x a → M.mem y b → M.mem y' b →
    M.F x p → M.F y q → M.F x p' → M.F y' q' → M.Edge g p q → M.Edge g p' q' → y = y')

-- Explicit encoding and decoding. LF parameters remove F from comprehension.
theorem decoded_graph (a b g l r : U) : ∃ h, M.GSpec h (fun x y =>
    ∃ p q, M.Edge l x p ∧ M.Edge r y q ∧ M.Edge g p q) := by
  apply M.makeGraph 0 (.existsE 0 3 (.existsE 0 4 (.conj (edgeF 0 1 3 l)
    (.conj (edgeF 0 2 4 r) (edgeF 0 3 4 g)))))
  intro z; strat

theorem encoded_graph (a b h l r : U) : ∃ g, M.GSpec g (fun p q =>
    ∃ x y, M.Edge l x p ∧ M.Edge r y q ∧ M.Edge h x y) := by
  apply M.makeGraph 0 (.existsE 0 3 (.existsE 0 4 (.conj (edgeF 0 3 1 l)
    (.conj (edgeF 0 4 2 r) (edgeF 0 3 4 h)))))
  intro z; strat

theorem decode {a b g : U} (ha : M.Obj a) (hb : M.Obj b) (hg : M.FMapOn a b g) :
    ∃ h, M.MapOn a b h ∧ ∀ x y, M.Edge h x y ↔
      (M.mem x a ∧ M.mem y b ∧ ∃ p q, M.F x p ∧ M.F y q ∧ M.Edge g p q) := by
  obtain ⟨l,_,hl⟩ := M.LF ha.1 ha.2
  obtain ⟨r,_,hr⟩ := M.LF hb.1 hb.2
  obtain ⟨h,hs⟩ := M.decoded_graph a b g l r
  have he : ∀ x y, M.Edge h x y ↔
      (M.mem x a ∧ M.mem y b ∧ ∃ p q, M.F x p ∧ M.F y q ∧ M.Edge g p q) := by
    intro x y
    rw [M.edge_spec hs x y]
    constructor
    · rintro ⟨p,q,hp,hq,he⟩
      exact ⟨((hl x p).mp hp).1,((hr y q).mp hq).1,p,q,((hl x p).mp hp).2,((hr y q).mp hq).2,he⟩
    · rintro ⟨hx,hy,p,q,hp,hq,he⟩
      exact ⟨p,q,(hl x p).mpr ⟨hx,hp⟩,(hr y q).mpr ⟨hy,hq⟩,he⟩
  refine ⟨h,⟨hs.1,?_,?_,?_⟩,he⟩
  · intro z hz
    obtain ⟨x,y,heq,hp⟩ := (hs.2 z).mp hz
    have hh := (he x y).mp ((M.edge_spec hs x y).mpr hp)
    exact ⟨x,y,heq,hh.1,hh.2.1⟩
  · intro x hx
    obtain ⟨y,p,q,hy,hp,hq,heq⟩ := hg.2.2.1 x hx
    exact ⟨y,hy,(he x y).mpr ⟨hx,hy,p,q,hp,hq,heq⟩⟩
  · intro x y y' hy hy'
    obtain ⟨hx,hyb,p,q,hp,hq,hg'⟩ := (he x y).mp hy
    obtain ⟨_,hyb',p',q',hp',hq',hg''⟩ := (he x y').mp hy'
    exact hg.2.2.2 x y y' p q p' q' hx hyb hyb' hp hq hp' hq' hg' hg''

theorem encode {a b h : U} (ha : M.Obj a) (hb : M.Obj b) (hh : M.MapOn a b h) :
    ∃ g, M.FMapOn a b g ∧ ∀ x y, M.mem x a → M.mem y b →
      (M.Edge h x y ↔ ∃ p q, M.F x p ∧ M.F y q ∧ M.Edge g p q) := by
  obtain ⟨l,_,hl⟩ := M.LF ha.1 ha.2
  obtain ⟨r,_,hr⟩ := M.LF hb.1 hb.2
  obtain ⟨g,hs⟩ := M.encoded_graph a b h l r
  have edge : ∀ p q, M.Edge g p q ↔ ∃ x y, M.mem x a ∧ M.mem y b ∧ M.F x p ∧ M.F y q ∧ M.Edge h x y := by
    intro p q
    rw [M.edge_spec hs p q]
    constructor
    · rintro ⟨x,y,hp,hq,he⟩
      exact ⟨x,y,((hl x p).mp hp).1,((hr y q).mp hq).1,((hl x p).mp hp).2,((hr y q).mp hq).2,he⟩
    · rintro ⟨x,y,hx,hy,hp,hq,he⟩
      exact ⟨x,y,(hl x p).mpr ⟨hx,hp⟩,(hr y q).mpr ⟨hy,hq⟩,he⟩
  have corr : ∀ x y, M.mem x a → M.mem y b →
      (M.Edge h x y ↔ ∃ p q, M.F x p ∧ M.F y q ∧ M.Edge g p q) := by
    intro x y hx hy
    constructor
    · intro he
      obtain ⟨p,hp⟩ := ha.2 x hx
      obtain ⟨q,hq⟩ := hb.2 y hy
      exact ⟨p,q,hp,hq,(edge p q).mpr ⟨x,y,hx,hy,hp,hq,he⟩⟩
    · rintro ⟨p,q,hp,hq,he⟩
      obtain ⟨x',y',_,_,hp',hq',he'⟩ := (edge p q).mp he
      have ex : x = x' := (M.F1 hp hp').mpr rfl
      have ey : y = y' := (M.F1 hq hq').mpr rfl
      subst x'; subst y'; exact he'
  refine ⟨g,⟨hs.1,?_,?_,?_⟩,corr⟩
  · intro z hz
    obtain ⟨p,q,he,hpq⟩ := (hs.2 z).mp hz
    obtain ⟨x,y,hx,hy,hp,hq,_⟩ := (edge p q).mp ((M.edge_spec hs p q).mpr hpq)
    exact ⟨x,y,p,q,he,hx,hy,hp,hq⟩
  · intro x hx
    obtain ⟨y,hy,he⟩ := hh.total x hx
    obtain ⟨p,q,hp,hq,he'⟩ := (corr x y hx hy).mp he
    exact ⟨y,p,q,hy,hp,hq,he'⟩
  · intro x y y' p q p' q' hx hy hy' hp hq hp' hq' he he'
    exact hh.single ((corr x y hx hy).mpr ⟨p,q,hp,hq,he⟩)
      ((corr x y' hx hy').mpr ⟨p',q',hp',hq',he'⟩)

-- Graph correspondence is bijective, not merely a pair of existence statements.
def Corresponds (a b g h : U) : Prop := ∀ x y, M.Edge h x y ↔
  (M.mem x a ∧ M.mem y b ∧ ∃ p q, M.F x p ∧ M.F y q ∧ M.Edge g p q)

theorem decoded_unique {a b g h k : U} (hh : M.MapOn a b h) (hk : M.MapOn a b k)
    (ch : M.Corresponds a b g h) (ck : M.Corresponds a b g k) : h = k := by
  apply M.map_ext hh hk
  intro x y
  exact (ch x y).trans (ck x y).symm

theorem encoded_unique {a b g g' h : U} (hg : M.FMapOn a b g) (hg' : M.FMapOn a b g')
    (ch : M.Corresponds a b g h) (ch' : M.Corresponds a b g' h) : g = g' := by
  apply M.ext hg.1 hg'.1
  intro w
  constructor
  · intro hw
    obtain ⟨x,y,p,q,he,hx,hy,hp,hq⟩ := hg.2.1 w hw
    have eg : M.Edge g p q := by
      rw [he] at hw
      exact hw
    have eh := (ch x y).mpr ⟨hx,hy,p,q,hp,hq,eg⟩
    obtain ⟨_,_,p',q',hp',hq',eg'⟩ := (ch' x y).mp eh
    have ep : p = p' := (M.F1 hp hp').mp rfl
    have eq : q = q' := (M.F1 hq hq').mp rfl
    subst p'; subst q'; subst w; exact eg'
  · intro hw
    obtain ⟨x,y,p,q,he,hx,hy,hp,hq⟩ := hg'.2.1 w hw
    have eg : M.Edge g' p q := by
      rw [he] at hw
      exact hw
    have eh := (ch' x y).mpr ⟨hx,hy,p,q,hp,hq,eg⟩
    obtain ⟨_,_,p',q',hp',hq',eg'⟩ := (ch x y).mp eh
    have ep : p = p' := (M.F1 hp hp').mp rfl
    have eq : q = q' := (M.F1 hq hq').mp rfl
    subst p'; subst q'; subst w; exact eg'

theorem unique_encoding {a b h : U} (ha : M.Obj a) (hb : M.Obj b) (hh : M.MapOn a b h) :
    ∃ g, M.FMapOn a b g ∧ M.Corresponds a b g h ∧
      ∀ g', M.FMapOn a b g' → M.Corresponds a b g' h → g' = g := by
  obtain ⟨g,hg,he⟩ := M.encode ha hb hh
  have corr : M.Corresponds a b g h := by
    intro x y
    constructor
    · intro e
      have bds := M.bounds hh e
      exact ⟨bds.1,bds.2,(he x y bds.1 bds.2).mp e⟩
    · rintro ⟨hx,hy,e⟩
      exact (he x y hx hy).mpr e
  exact ⟨g,hg,corr,fun g' hg' c' => M.encoded_unique hg' hg c' corr⟩

theorem unique_decoding {a b g : U} (ha : M.Obj a) (hb : M.Obj b) (hg : M.FMapOn a b g) :
    ∃ h, M.MapOn a b h ∧ M.Corresponds a b g h ∧
      ∀ k, M.MapOn a b k → M.Corresponds a b g k → k = h := by
  obtain ⟨h,hh,hc⟩ := M.decode ha hb hg
  exact ⟨h,hh,hc,fun k hk ck => M.decoded_unique hk hh ck hc⟩

-- Composition, identity and cancellation are expressed through actual graph edges.
def CompEdge (g h x z : U) : Prop := ∃ y, M.Edge g x y ∧ M.Edge h y z

theorem identity_graph (a : U) : ∃ g, M.GSpec g (fun x y => M.mem x a ∧ x = y) := by
  apply M.makeGraph 0 (.conj (inF 0 1 a) (.equal (v 0 1) (v 0 2)))
  intro z; strat

theorem identity (a : U) : ∃ g, M.MapOn a a g ∧ ∀ x y, M.Edge g x y ↔ M.mem x a ∧ x = y := by
  obtain ⟨g,hg⟩ := M.identity_graph a
  refine ⟨g,M.map_of_spec hg ?_ ?_ ?_,M.edge_spec hg⟩
  · rintro x y ⟨hx,rfl⟩; exact ⟨hx,hx⟩
  · intro x hx; exact ⟨x,hx,rfl⟩
  · rintro x y z ⟨_,rfl⟩ ⟨_,rfl⟩; rfl

theorem composition {a b c g h : U} (hg : M.MapOn a b g) (hh : M.MapOn b c h) :
    ∃ r, M.MapOn a c r ∧ ∀ x z, M.Edge r x z ↔ M.CompEdge g h x z := by
  have ex : ∃ r, M.GSpec r (M.CompEdge g h) := by
    apply M.makeGraph 0 (.existsE 0 3 (.conj (edgeF 0 1 3 g) (edgeF 0 3 2 h)))
    intro z; simp [CompEdge, graphF, Formula.eval, Term.eval, put, v, k, edgeF, Edge]
  obtain ⟨r,hr⟩ := ex
  refine ⟨r,M.map_of_spec hr ?_ ?_ ?_,M.edge_spec hr⟩
  · rintro x z ⟨y,hy,hz⟩; exact ⟨(M.bounds hg hy).1,(M.bounds hh hz).2⟩
  · intro x hx
    obtain ⟨y,hy,he⟩ := hg.total x hx
    obtain ⟨z,_,hz⟩ := hh.total y hy
    exact ⟨z,y,he,hz⟩
  · rintro x z z' ⟨y,hy,hz⟩ ⟨y',hy',hz'⟩
    have e := hg.single hy hy'
    subst y'; exact hh.single hz hz'

def Epi (a b g : U) : Prop := ∀ c, M.Obj c → ∀ h k,
  M.MapOn b c h → M.MapOn b c k →
  (∀ x z, M.CompEdge g h x z ↔ M.CompEdge g k x z) → h = k

def Mono (a b g : U) : Prop := ∀ c, M.Obj c → ∀ h k,
  M.MapOn c a h → M.MapOn c a k →
  (∀ x z, M.CompEdge h g x z ↔ M.CompEdge k g x z) → h = k

theorem const_graph (a y : U) : ∃ g, M.GSpec g (fun x z => M.mem x a ∧ z = y) := by
  apply M.makeGraph 0 (.conj (inF 0 1 a) (.equal (v 0 2) (k 0 y)))
  intro z; strat

theorem constant {a b y : U} (hy : M.mem y b) : ∃ g, M.MapOn a b g ∧
    ∀ x z, M.Edge g x z ↔ M.mem x a ∧ z = y := by
  obtain ⟨g,hg⟩ := M.const_graph a y
  refine ⟨g,M.map_of_spec hg ?_ ?_ ?_,M.edge_spec hg⟩
  · rintro x z ⟨hx,rfl⟩; exact ⟨hx,hy⟩
  · intro x hx; exact ⟨y,hx,rfl⟩
  · rintro x z z' ⟨_,rfl⟩ ⟨_,rfl⟩; rfl

theorem singleton_obj {a b : U} (ha : ∃ y, M.F a y) (hb : M.Spec b (fun x => x = a)) : M.Obj b := by
  refine ⟨hb.1,?_⟩
  intro x hx
  have e := (hb.2 x).mp hx
  subst x; exact ha

-- Well-pointedness, including nondegeneracy. 1 is a singleton of a set.
def Terminal (one : U) : Prop := M.Obj one ∧ ∀ a, M.Obj a → ∃ g,
  M.MapOn a one g ∧ ∀ h, M.MapOn a one h → h = g

def Initial (zero : U) : Prop := M.Obj zero ∧ ∀ a, M.Obj a → ∃ g,
  M.MapOn zero a g ∧ ∀ h, M.MapOn zero a h → h = g

def Generator (one : U) : Prop := ∀ a b, M.Obj a → M.Obj b → ∀ g h,
  M.MapOn a b g → M.MapOn a b h →
  (∀ p, M.MapOn one a p → ∀ x z, M.CompEdge p g x z ↔ M.CompEdge p h x z) → g = h

theorem well_pointed : ∃ zero one, M.Initial zero ∧ M.Terminal one ∧ M.Generator one ∧
    (∀ g, ¬ M.MapOn one zero g) := by
  obtain ⟨e,he⟩ := M.empty_exists
  obtain ⟨one,ho⟩ := M.singleton_exists e
  have eo : M.Obj e := ⟨he.1,fun x hx => False.elim ((he.2 x).mp hx)⟩
  have oo := M.singleton_obj (M.F3 he.1) ho
  have em : M.mem e one := (ho.2 e).mpr rfl
  refine ⟨e,one,⟨eo,?_⟩,⟨oo,?_⟩,?_,?_⟩
  · intro a ha
    have hg : M.MapOn e a e := ⟨he.1,
      fun z hz => False.elim ((he.2 z).mp hz),
      fun x hx => False.elim ((he.2 x).mp hx),
      fun h _ => False.elim ((he.2 _).mp h)⟩
    refine ⟨e,hg,?_⟩
    intro h hh
    apply M.map_ext hh hg
    intro x y
    exact ⟨fun hxy => False.elim ((he.2 x).mp (M.bounds hh hxy).1),
      fun hxy => False.elim ((he.2 _).mp hxy)⟩
  · intro a ha
    obtain ⟨g,hg,hge⟩ := M.constant (a := a) em
    refine ⟨g,hg,?_⟩
    intro h hh
    apply M.map_ext hh hg
    intro x y
    rw [hge]
    constructor
    · intro hxy
      have hb := M.bounds hh hxy
      exact ⟨hb.1,(ho.2 y).mp hb.2⟩
    · rintro ⟨hx,eq⟩
      subst y
      obtain ⟨y,hy,hxy⟩ := hh.total x hx
      have eq := (ho.2 y).mp hy
      subst y; exact hxy
  · intro a b ha hb g h hg hh test
    apply M.map_ext hg hh
    intro x y
    constructor
    · intro hxy
      have hx := (M.bounds hg hxy).1
      obtain ⟨p,hp,hpe⟩ := M.constant (a := one) hx
      obtain ⟨w,hew,hwy⟩ := (test p hp e y).mp ⟨x,(hpe e x).mpr ⟨em,rfl⟩,hxy⟩
      have eq := ((hpe e w).mp hew).2
      subst w; exact hwy
    · intro hxy
      have hx := (M.bounds hh hxy).1
      obtain ⟨p,hp,hpe⟩ := M.constant (a := one) hx
      obtain ⟨w,hew,hwy⟩ := (test p hp e y).mpr ⟨x,(hpe e x).mpr ⟨em,rfl⟩,hxy⟩
      have eq := ((hpe e w).mp hew).2
      subst w; exact hwy
  · intro g hg
    obtain ⟨y,hy,_⟩ := hg.total e em
    exact (he.2 y).mp hy

theorem mono_iff_inj {a b g : U} (hg : M.MapOn a b g) : M.Mono a b g ↔ M.Inj g := by
  constructor
  · intro mono x y z hx hy
    obtain ⟨e,he⟩ := M.empty_exists
    obtain ⟨one,ho⟩ := M.singleton_exists e
    have oo := M.singleton_obj (M.F3 he.1) ho
    have em := (ho.2 e).mpr rfl
    obtain ⟨p,hp,hpe⟩ := M.constant (a := one) (M.bounds hg hx).1
    obtain ⟨q,hq,hqe⟩ := M.constant (a := one) (M.bounds hg hy).1
    have pq : p = q := by
      apply mono one oo p q hp hq
      intro w t
      constructor
      · rintro ⟨i,hi,hit⟩
        obtain ⟨hw,eq⟩ := (hpe w i).mp hi
        subst i
        have et : t = z := hg.single hit hx
        subst t; exact ⟨y,(hqe w y).mpr ⟨hw,rfl⟩,hy⟩
      · rintro ⟨i,hi,hit⟩
        obtain ⟨hw,eq⟩ := (hqe w i).mp hi
        subst i
        have et : t = z := hg.single hit hy
        subst t; exact ⟨x,(hpe w x).mpr ⟨hw,rfl⟩,hx⟩
    have ex := (hpe e x).mpr ⟨em,rfl⟩
    rw [pq] at ex
    exact ((hqe e x).mp ex).2
  · intro inj c hc h k hh hk eq
    apply M.map_ext hh hk
    intro x y
    constructor
    · intro e
      obtain ⟨z,_,hz⟩ := hg.total y (M.bounds hh e).2
      obtain ⟨w,hw,hwz⟩ := (eq x z).mp ⟨y,e,hz⟩
      have ew : w = y := inj hwz hz
      subst w; exact hw
    · intro e
      obtain ⟨z,_,hz⟩ := hg.total y (M.bounds hk e).2
      obtain ⟨w,hw,hwz⟩ := (eq x z).mpr ⟨y,e,hz⟩
      have ew : w = y := inj hwz hz
      subst w; exact hw

-- Boolean subobjects: each mono is represented by an actual subset; complements
-- are again objects. Subset order is exactly factorization order (below).
theorem image_exists (a g : U) : ∃ i, M.Spec i (fun y => ∃ x, M.mem x a ∧ M.Edge g x y) := by
  apply M.makeSet 0 (.existsE 0 1 (.conj (inF 0 1 a) (edgeF 0 1 0 g)))
  intro y; strat

theorem restrict_graph (a b g : U) : ∃ h, M.GSpec h (fun x y => M.mem x a ∧ M.mem y b ∧ M.Edge g x y) := by
  apply M.makeGraph 0 (.conj (inF 0 1 a) (.conj (inF 0 2 b) (edgeF 0 1 2 g)))
  intro z; strat

theorem reverse_graph (a b g : U) : ∃ h, M.GSpec h (fun x y => M.mem x b ∧ M.mem y a ∧ M.Edge g y x) := by
  apply M.makeGraph 0 (.conj (inF 0 1 b) (.conj (inF 0 2 a) (edgeF 0 2 1 g)))
  intro z; strat

theorem complement_exists (a i : U) : ∃ j, M.Spec j (fun x => M.mem x a ∧ ¬ M.mem x i) := by
  apply M.makeSet 0 (.conj (inF 0 0 a) (.neg (inF 0 0 i)))
  intro x; strat

theorem inclusion {a b : U} (hsub : M.Sub a b) : ∃ g, M.MapOn a b g ∧
    ∀ x y, M.Edge g x y ↔ M.mem x a ∧ x = y := by
  obtain ⟨g,hg⟩ := M.identity_graph a
  refine ⟨g,M.map_of_spec hg ?_ ?_ ?_,M.edge_spec hg⟩
  · rintro x y ⟨hx,rfl⟩; exact ⟨hx,hsub hx⟩
  · intro x hx; exact ⟨x,hx,rfl⟩
  · rintro x y z ⟨_,rfl⟩ ⟨_,rfl⟩; rfl

def IsoGraphs (a b g h : U) : Prop := M.MapOn a b g ∧ M.MapOn b a h ∧
  (∀ x y, M.CompEdge g h x y ↔ M.mem x a ∧ x = y) ∧
  (∀ x y, M.CompEdge h g x y ↔ M.mem x b ∧ x = y)

theorem mono_image {a b g : U} (hb : M.Obj b) (hg : M.MapOn a b g) (hm : M.Mono a b g) :
    ∃ i f r j, M.Obj i ∧ M.Sub i b ∧ M.IsoGraphs a i f r ∧ M.MapOn i b j ∧
      (∀ x y, M.Edge j x y ↔ M.mem x i ∧ x = y) ∧
      ∀ x y, M.Edge g x y ↔ M.CompEdge f j x y := by
  have inj := (M.mono_iff_inj hg).mp hm
  obtain ⟨i,hi⟩ := M.image_exists a g
  have sub : M.Sub i b := by
    intro y hy
    obtain ⟨x,_,he⟩ := (hi.2 y).mp hy
    exact (M.bounds hg he).2
  have io := M.sub_obj hb hi.1 sub
  obtain ⟨f,hf⟩ := M.restrict_graph a i g
  obtain ⟨r,hr⟩ := M.reverse_graph a i g
  have fe : ∀ x y, M.Edge f x y ↔ M.Edge g x y := by
    intro x y
    rw [M.edge_spec hf x y]
    constructor
    · exact fun h => h.2.2
    · intro h
      have hx := (M.bounds hg h).1
      exact ⟨hx,(hi.2 y).mpr ⟨x,hx,h⟩,h⟩
  have re : ∀ x y, M.Edge r x y ↔ M.Edge g y x := by
    intro x y
    rw [M.edge_spec hr x y]
    constructor
    · exact fun h => h.2.2
    · intro h
      have hy := (M.bounds hg h).1
      exact ⟨(hi.2 x).mpr ⟨y,hy,h⟩,hy,h⟩
  have fm : M.MapOn a i f := by
    apply M.map_of_spec hf
    · intro x y h; exact ⟨h.1,h.2.1⟩
    · intro x hx
      obtain ⟨y,_,he⟩ := hg.total x hx
      exact ⟨y,hx,(hi.2 y).mpr ⟨x,hx,he⟩,he⟩
    · intro x y z hy hz; exact hg.single hy.2.2 hz.2.2
  have rm : M.MapOn i a r := by
    apply M.map_of_spec hr
    · intro x y h; exact ⟨h.1,h.2.1⟩
    · intro x hx
      obtain ⟨y,hy,he⟩ := (hi.2 x).mp hx
      exact ⟨y,hx,hy,he⟩
    · intro x y z hy hz; exact inj hy.2.2 hz.2.2
  obtain ⟨j,jm,je⟩ := M.inclusion sub
  refine ⟨i,f,r,j,io,sub,⟨fm,rm,?_,?_⟩,jm,je,?_⟩
  · intro x y
    constructor
    · rintro ⟨w,hx,hy⟩
      exact ⟨(M.bounds fm hx).1,inj ((fe x w).mp hx) ((re w y).mp hy)⟩
    · rintro ⟨hx,eq⟩
      subst y
      obtain ⟨w,_,he⟩ := fm.total x hx
      exact ⟨w,he,(re w x).mpr ((fe x w).mp he)⟩
  · intro x y
    constructor
    · rintro ⟨w,hx,hy⟩
      exact ⟨(M.bounds rm hx).1,hg.single ((re x w).mp hx) ((fe w y).mp hy)⟩
    · rintro ⟨hx,eq⟩
      subst y
      obtain ⟨w,_,he⟩ := rm.total x hx
      exact ⟨w,he,(fe w x).mpr ((re x w).mp he)⟩
  · intro x y
    constructor
    · intro he
      have ef := (fe x y).mpr he
      exact ⟨y,ef,(je y y).mpr ⟨(M.bounds fm ef).2,rfl⟩⟩
    · rintro ⟨w,hw,he⟩
      have eq := ((je w y).mp he).2
      subst w; exact (fe x y).mp hw

theorem subset_factorization {a i j : U} (hi : M.Sub i a) (hj : M.Sub j a)
    {f g : U} (hf : ∀ x y, M.Edge f x y ↔ M.mem x i ∧ x = y)
    (hg : ∀ x y, M.Edge g x y ↔ M.mem x j ∧ x = y) :
    M.Sub i j ↔ ∃ r, M.MapOn i j r ∧ ∀ x y, M.Edge f x y ↔ M.CompEdge r g x y := by
  constructor
  · intro sub
    obtain ⟨r,hr,re⟩ := M.inclusion sub
    refine ⟨r,hr,?_⟩
    intro x y
    constructor
    · intro h
      obtain ⟨hx,eq⟩ := (hf x y).mp h
      subst y
      exact ⟨x,(re x x).mpr ⟨hx,rfl⟩,(hg x x).mpr ⟨sub hx,rfl⟩⟩
    · rintro ⟨w,hw,hy⟩
      obtain ⟨hx,eq⟩ := (re x w).mp hw
      subst w
      exact (hf x y).mpr ⟨hx,((hg x y).mp hy).2⟩
  · rintro ⟨r,hr,he⟩ x hx
    obtain ⟨w,_,hw⟩ := (he x x).mp ((hf x x).mpr ⟨hx,rfl⟩)
    obtain ⟨hwm,eq⟩ := (hg w x).mp hw
    simpa [eq] using hwm

theorem boolean_subsets {a i : U} (ha : M.Obj a) (hi : M.isSet i) (hs : M.Sub i a) :
    ∃ j, M.Obj j ∧ M.Sub j a ∧
      (∀ x, M.mem x i → M.mem x j → False) ∧
      (∀ x, M.mem x a → M.mem x i ∨ M.mem x j) := by
  classical
  obtain ⟨j,hj⟩ := M.complement_exists a i
  have sub : M.Sub j a := fun {_} h => ((hj.2 _).mp h).1
  refine ⟨j,M.sub_obj ha hj.1 sub,sub,?_,?_⟩
  · intro x hx hx'; exact ((hj.2 x).mp hx').2 hx
  · intro x hx
    by_cases h : M.mem x i
    · exact Or.inl h
    · exact Or.inr ((hj.2 x).mpr ⟨hx,h⟩)

-- These two theorems together with subset_factorization state Booleanity in
-- the usual subobject-order presentation of an elementary topos.

-- Categorical epimorphisms and choice.
theorem char_graph (a b c d : U) : ∃ g, M.GSpec g (fun x y => M.mem x a ∧
    ((x = b ∧ y = c) ∨ (x ≠ b ∧ y = d))) := by
  apply M.makeGraph 0 (.conj (inF 0 1 a) (.disj
    (.conj (.equal (v 0 1) (k 0 b)) (.equal (v 0 2) (k 0 c)))
    (.conj (.neg (.equal (v 0 1) (k 0 b))) (.equal (v 0 2) (k 0 d)))))
  intro z; strat

theorem epi_iff_surj {a b g : U} (hg : M.MapOn a b g) : M.Epi a b g ↔ M.Surj b g := by
  classical
  constructor
  · intro epi y hy
    by_cases hn : ∃ x, M.Edge g x y
    · exact hn
    exfalso
    obtain ⟨c,d,hcd,hc,hd⟩ := M.distinct
    obtain ⟨two,ht⟩ := M.two_exists c d
    have tc : M.mem c two := (ht.2 c).mpr (Or.inl rfl)
    have td : M.mem d two := (ht.2 d).mpr (Or.inr rfl)
    have two_obj : M.Obj two := by
      refine ⟨ht.1,?_⟩
      intro x hx
      rcases (ht.2 x).mp hx with rfl | rfl
      · exact M.F3 hc
      · exact M.F3 hd
    obtain ⟨p,hp⟩ := M.char_graph b y c d
    have pm : M.MapOn b two p := by
      apply M.map_of_spec hp
      · rintro x w ⟨hx,h⟩
        rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩
        · exact ⟨hx,tc⟩
        · exact ⟨hx,td⟩
      · intro x hx
        by_cases e : x = y
        · exact ⟨c,hx,Or.inl ⟨e,rfl⟩⟩
        · exact ⟨d,hx,Or.inr ⟨e,rfl⟩⟩
      · rintro x w w' ⟨_,h⟩ ⟨_,h'⟩
        rcases h with ⟨he,rfl⟩ | ⟨he,rfl⟩ <;>
          rcases h' with ⟨he',rfl⟩ | ⟨he',rfl⟩
        · rfl
        · exact False.elim (he' he)
        · exact False.elim (he he')
        · rfl
    obtain ⟨q,qm,qe⟩ := M.constant (a := b) td
    have pq : p = q := by
      apply epi two two_obj p q pm qm
      intro x z
      constructor
      · rintro ⟨w,hw,hz⟩
        have hwy : w ≠ y := fun eq => hn ⟨x,eq ▸ hw⟩
        obtain ⟨hb,h⟩ := (M.edge_spec hp w z).mp hz
        rcases h with ⟨he,_⟩ | ⟨_,he⟩
        · exact False.elim (hwy he)
        · exact ⟨w,hw,(qe w z).mpr ⟨hb,he⟩⟩
      · rintro ⟨w,hw,hz⟩
        have hwy : w ≠ y := fun eq => hn ⟨x,eq ▸ hw⟩
        obtain ⟨hb,he⟩ := (qe w z).mp hz
        exact ⟨w,hw,(M.edge_spec hp w z).mpr ⟨hb,Or.inr ⟨hwy,he⟩⟩⟩
    have h : M.Edge p y c := (M.edge_spec hp y c).mpr ⟨hy,Or.inl ⟨rfl,rfl⟩⟩
    rw [pq] at h
    exact hcd ((qe y c).mp h).2
  · intro surj c hc h k hh hk eq
    apply M.map_ext hh hk
    intro y z
    constructor
    · intro he
      obtain ⟨x,hx⟩ := surj y (M.bounds hh he).1
      obtain ⟨w,hw,hwz⟩ := (eq x z).mp ⟨y,hx,he⟩
      have ew : w = y := hg.single hw hx
      subst w; exact hwz
    · intro he
      obtain ⟨x,hx⟩ := surj y (M.bounds hk he).1
      obtain ⟨w,hw,hwz⟩ := (eq x z).mpr ⟨y,hx,he⟩
      have ew : w = y := hg.single hw hx
      subst w; exact hwz

def SectionOf (a b g r : U) : Prop := M.MapOn b a r ∧
  ∀ x y, M.CompEdge r g x y ↔ M.mem x b ∧ x = y

def AmbientChoice : Prop := ∀ a b g, M.isSet a → M.isSet b → M.MapOn a b g → M.Surj b g →
  ∃ r, M.SectionOf a b g r

def CategoricalChoice : Prop := ∀ a b g, M.Obj a → M.Obj b → M.MapOn a b g → M.Epi a b g →
  ∃ r, M.SectionOf a b g r

theorem choice_forward (ac : M.AmbientChoice) : M.CategoricalChoice := by
  intro a b g ha hb hg he
  exact ac a b g ha.1 hb.1 hg ((M.epi_iff_surj hg).mp he)

-- Singleton image and type-raised graph: no singleton map is assumed to be a
-- set-function between a set and its singleton image.
def IsSingleton (s x : U) : Prop := M.isSet s ∧ ∀ w, M.mem w s ↔ w = x

def singleF (t si xi wi : Nat) : Formula U := .conj (.seth (v (t+1) si))
  (.forallE t wi (.bi (.member (v t wi) (v (t+1) si)) (.equal (v t wi) (v t xi))))

theorem singleton_image (a : U) : ∃ b, M.Spec b (fun s => ∃ x, M.mem x a ∧ M.IsSingleton s x) := by
  apply M.makeSet 1 (.existsE 0 1 (.conj (inF 0 1 a) (singleF 0 0 1 2)))
  intro s; simp [singleF, IsSingleton, Formula.eval, Term.eval, put, v, k, inF]

theorem singleton_injective {s t x y : U} (hs : M.IsSingleton s x) (ht : M.IsSingleton t y) :
    s = t ↔ x = y := by
  constructor
  · intro e; subst t
    exact (ht.2 x).mp ((hs.2 x).mpr rfl)
  · intro e; subst y
    exact M.ext hs.1 ht.1 (fun w => (hs.2 w).trans (ht.2 w).symm)

theorem lift_graph (g : U) : ∃ h, M.GSpec h (fun s t => ∃ x y,
    M.IsSingleton s x ∧ M.IsSingleton t y ∧ M.Edge g x y) := by
  apply M.makeGraph 1 (.existsE 0 3 (.existsE 0 4 (.conj (singleF 0 1 3 5)
    (.conj (singleF 0 2 4 5) (edgeF 0 3 4 g)))))
  intro z; simp [singleF, IsSingleton, Formula.eval, Term.eval, put, v, k, edgeF, Edge, graphF]

theorem lower_graph (r : U) : ∃ h, M.GSpec h (fun x y => ∃ s t,
    M.IsSingleton s x ∧ M.IsSingleton t y ∧ M.Edge r s t) := by
  apply M.makeGraph 0 (.existsE 1 3 (.existsE 1 4 (.conj (singleF 0 3 1 5)
    (.conj (singleF 0 4 2 5) (edgeF 1 3 4 r)))))
  intro z; simp [singleF, IsSingleton, Formula.eval, Term.eval, put, v, k, edgeF, Edge, graphF]

theorem choice_backward (ac : M.CategoricalChoice) : M.AmbientChoice := by
  intro a b g ha hb hg surj
  obtain ⟨a',ha'⟩ := M.singleton_image a
  obtain ⟨b',hb'⟩ := M.singleton_image b
  have ao : M.Obj a' := ⟨ha'.1,fun s hs => by
    obtain ⟨x,_,hx⟩ := (ha'.2 s).mp hs
    exact M.F3 hx.1⟩
  have bo : M.Obj b' := ⟨hb'.1,fun s hs => by
    obtain ⟨x,_,hx⟩ := (hb'.2 s).mp hs
    exact M.F3 hx.1⟩
  obtain ⟨l,hl⟩ := M.lift_graph g
  have lm : M.MapOn a' b' l := by
    apply M.map_of_spec hl
    · rintro s t ⟨x,y,hx,hy,he⟩
      have h := M.bounds hg he
      exact ⟨(ha'.2 s).mpr ⟨x,h.1,hx⟩,(hb'.2 t).mpr ⟨y,h.2,hy⟩⟩
    · intro s hs
      obtain ⟨x,hx,hsx⟩ := (ha'.2 s).mp hs
      obtain ⟨y,_,he⟩ := hg.total x hx
      obtain ⟨t,ht⟩ := M.singleton_exists y
      exact ⟨t,x,y,hsx,ht,he⟩
    · rintro s t t' ⟨x,y,hx,hy,he⟩ ⟨x',y',hx',hy',he'⟩
      have ex := (M.singleton_injective hx hx').mp rfl
      subst x'
      exact (M.singleton_injective hy hy').mpr (hg.single he he')
  have ls : M.Surj b' l := by
    intro t ht
    obtain ⟨y,hy,hty⟩ := (hb'.2 t).mp ht
    obtain ⟨x,hx⟩ := surj y hy
    obtain ⟨s,hs⟩ := M.singleton_exists x
    exact ⟨s,(M.edge_spec hl s t).mpr ⟨x,y,hs,hty,hx⟩⟩
  obtain ⟨r,hr⟩ := ac a' b' l ao bo lm ((M.epi_iff_surj lm).mpr ls)
  obtain ⟨q,hq⟩ := M.lower_graph r
  have qm : M.MapOn b a q := by
    apply M.map_of_spec hq
    · rintro y x ⟨t,s,ht,hs,he⟩
      have h := M.bounds hr.1 he
      obtain ⟨y',hy',ht'⟩ := (hb'.2 t).mp h.1
      obtain ⟨x',hx',hs'⟩ := (ha'.2 s).mp h.2
      have ey := (M.singleton_injective ht ht').mp rfl
      have ex := (M.singleton_injective hs hs').mp rfl
      subst y'; subst x'; exact ⟨hy',hx'⟩
    · intro y hy
      obtain ⟨t,ht⟩ := M.singleton_exists y
      obtain ⟨s,hs,he⟩ := hr.1.total t ((hb'.2 t).mpr ⟨y,hy,ht⟩)
      obtain ⟨x,_,hsx⟩ := (ha'.2 s).mp hs
      exact ⟨x,t,s,ht,hsx,he⟩
    · rintro y x x' ⟨t,s,ht,hs,he⟩ ⟨t',s',ht',hs',he'⟩
      have et := (M.singleton_injective ht ht').mpr rfl
      subst t'
      exact (M.singleton_injective hs hs').mp (hr.1.single he he')
  refine ⟨q,qm,?_⟩
  intro y z
  constructor
  · rintro ⟨x,he,hez⟩
    obtain ⟨t,s,ht,hs,hrs⟩ := (M.edge_spec hq y x).mp he
    obtain ⟨w,hw⟩ := M.singleton_exists z
    have hlw := (M.edge_spec hl s w).mpr ⟨x,z,hs,hw,hez⟩
    have et := ((hr.2 t w).mp ⟨s,hrs,hlw⟩).2
    exact ⟨(M.bounds qm he).1,(M.singleton_injective ht hw).mp et⟩
  · rintro ⟨hy,eq⟩
    subst z
    obtain ⟨x,_,he⟩ := qm.total y hy
    obtain ⟨t,s,ht,hs,hrs⟩ := (M.edge_spec hq y x).mp he
    have htm := (M.bounds hr.1 hrs).1
    obtain ⟨w,hrw,hlw⟩ := (hr.2 t t).mpr ⟨htm,rfl⟩
    have ew := hr.1.single hrs hrw
    subst w
    obtain ⟨x',y',hs',ht',hg'⟩ := (M.edge_spec hl s t).mp hlw
    have ex := (M.singleton_injective hs hs').mp rfl
    have ey := (M.singleton_injective ht ht').mp rfl
    subst x'; subst y'; exact ⟨x,he,hg'⟩

theorem choice_iff : M.CategoricalChoice ↔ M.AmbientChoice :=
  ⟨M.choice_backward,M.choice_forward⟩

-- NNO: construct infinity, rather than assuming it.
def Tag (a x y : U) : Prop := M.isSet x ∧ M.isSet y ∧
  ∀ w, M.mem w y ↔ ∃ q, M.mem q x ∧ w = M.pair q a

theorem tag_value (a x : U) : ∃ y, M.Spec y (fun w => ∃ q, M.mem q x ∧ w = M.pair q a) := by
  apply M.makeSet 0 (.existsE 0 1 (.conj (inF 0 1 x)
    (.equal (v 0 0) (.pair (v 0 1) (k 0 a)))))
  intro w; strat

theorem tag_graph (a : U) : ∃ g, M.GSpec g (M.Tag a) := by
  apply M.makeGraph 1 (.conj (.seth (v 1 1)) (.conj (.seth (v 1 2))
    (.forallE 0 3 (.bi (.member (v 0 3) (v 1 2))
      (.existsE 0 4 (.conj (.member (v 0 4) (v 1 1))
        (.equal (v 0 3) (.pair (v 0 4) (k 0 a)))))))))
  intro z; simp [Tag, graphF, Formula.eval, Term.eval, put, v, k]

theorem tag_injective {a x x' y : U} (h : M.Tag a x y) (h' : M.Tag a x' y) : x = x' := by
  apply M.ext h.1 h'.1
  intro q
  constructor
  · intro hq
    have hm := (h.2.2 (M.pair q a)).mpr ⟨q,hq,rfl⟩
    obtain ⟨r,hr,he⟩ := (h'.2.2 _).mp hm
    have eq := (M.pair_inj he).1
    simpa [← eq] using hr
  · intro hq
    have hm := (h'.2.2 (M.pair q a)).mpr ⟨q,hq,rfl⟩
    obtain ⟨r,hr,he⟩ := (h.2.2 _).mp hm
    have eq := (M.pair_inj he).1
    simpa [← eq] using hr

theorem dedekind_object : ∃ a z g, M.Obj a ∧ M.mem z a ∧ M.MapOn a a g ∧
    M.Inj g ∧ (∀ x, ¬ M.Edge g x z) := by
  obtain ⟨a,ha⟩ := M.all_sets
  have ao : M.Obj a := ⟨ha.1,fun x hx => M.F3 ((ha.2 x).mp hx)⟩
  obtain ⟨b,c,hbc,_,_⟩ := M.distinct
  obtain ⟨z,hz⟩ := M.singleton_exists (M.pair b c)
  obtain ⟨g,hg⟩ := M.tag_graph b
  have gm : M.MapOn a a g := by
    apply M.map_of_spec hg
    · intro x y h
      exact ⟨(ha.2 x).mpr h.1,(ha.2 y).mpr h.2.1⟩
    · intro x hx
      obtain ⟨y,hy⟩ := M.tag_value b x
      exact ⟨y,(ha.2 x).mp hx,hy.1,hy.2⟩
    · intro x y y' h h'
      exact M.ext h.2.1 h'.2.1 (fun w => (h.2.2 w).trans (h'.2.2 w).symm)
  refine ⟨a,z,g,ao,(ha.2 z).mpr hz.1,gm,?_,?_⟩
  · intro x x' y hx hx'
    exact M.tag_injective ((M.edge_spec hg x y).mp hx) ((M.edge_spec hg x' y).mp hx')
  · intro x hx
    have h := (M.edge_spec hg x z).mp hx
    obtain ⟨q,_,he⟩ := (h.2.2 (M.pair b c)).mp ((hz.2 _).mpr rfl)
    exact hbc (M.pair_inj he).2.symm

def InductiveOn (a z s i : U) : Prop := M.isSet i ∧ M.Sub i a ∧ M.mem z i ∧
  ∀ x y, M.mem x i → M.Edge s x y → M.mem y i

-- Variable 0: candidate element; variable (type 1, name 1): inductive set.
-- Variables (type 0, names 2 and 3): elements of that set.
def inductiveF (a z s : U) : Formula U :=
  .conj (.seth (v 1 1)) (.conj
    (.forallE 0 2 (.impl (.member (v 0 2) (v 1 1)) (inF 0 2 a)))
    (.conj (.member (k 0 z) (v 1 1))
      (.forallE 0 2 (.forallE 0 3 (.impl (.member (v 0 2) (v 1 1))
        (.impl (edgeF 0 2 3 s) (.member (v 0 3) (v 1 1))))))))

theorem least_inductive (a z s : U) : ∃ n, M.Spec n (fun x => M.mem x a ∧
    ∀ i, M.InductiveOn a z s i → M.mem x i) := by
  apply M.makeSet 0 (.conj (inF 0 0 a)
    (.forallE 1 1 (.impl (inductiveF a z s) (.member (v 0 0) (v 1 1)))))
  intro x; simp [inductiveF, InductiveOn, Sub, Edge, Formula.eval, Term.eval, put, v, k, inF, edgeF]

structure PeanoObject (n z s : U) : Prop where
  obj : M.Obj n
  zero : M.mem z n
  succ : M.MapOn n n s
  inj : M.Inj s
  no_pred : ∀ x, ¬ M.Edge s x z
  induction : ∀ i, M.isSet i → M.Sub i n → M.mem z i →
    (∀ x y, M.mem x i → M.Edge s x y → M.mem y i) → M.Sub n i

theorem peano_object : ∃ n z s, M.PeanoObject n z s := by
  obtain ⟨a,z,g,ao,hz,hg,inj,nopred⟩ := M.dedekind_object
  obtain ⟨n,hn⟩ := M.least_inductive a z g
  have na : M.Sub n a := fun {_} h => ((hn.2 _).mp h).1
  have nz : M.mem z n := (hn.2 z).mpr ⟨hz,fun i hi => hi.2.2.1⟩
  have closed : ∀ x y, M.mem x n → M.Edge g x y → M.mem y n := by
    intro x y hx he
    refine (hn.2 y).mpr ⟨(M.bounds hg he).2,?_⟩
    intro i hi
    exact hi.2.2.2 x y (((hn.2 x).mp hx).2 i hi) he
  obtain ⟨s,hs⟩ := M.restrict_graph n n g
  have sm : M.MapOn n n s := by
    apply M.map_of_spec hs
    · intro x y h; exact ⟨h.1,h.2.1⟩
    · intro x hx
      obtain ⟨y,_,he⟩ := hg.total x (na hx)
      exact ⟨y,hx,closed x y hx he,he⟩
    · intro x y y' hy hy'; exact hg.single hy.2.2 hy'.2.2
  refine ⟨n,z,s,M.sub_obj ao hn.1 na,nz,sm,?_,?_,?_⟩
  · intro x y w hx hy
    exact inj ((M.edge_spec hs x w).mp hx).2.2 ((M.edge_spec hs y w).mp hy).2.2
  · intro x hx
    exact nopred x ((M.edge_spec hs x z).mp hx).2.2
  · intro i hi sub hz' step x hx
    have gi : M.InductiveOn a z g i := by
      refine ⟨hi,fun {_} h => na (sub h),hz',?_⟩
      intro p q hp hq
      have pn := sub hp
      exact step p q hp ((M.edge_spec hs p q).mpr ⟨pn,closed p q pn hq,hq⟩)
    exact ((hn.2 x).mp hx).2 i gi

-- The least closed relation implements recursion, with no use of meta-level
-- natural number recursion or of a natural numbers set axiom.
def ClosedRel (n z s a a0 f r : U) : Prop := M.isSet r ∧
  (∀ w, M.mem w r → ∃ x y, w = M.pair x y ∧ M.mem x n ∧ M.mem y a) ∧
  M.Edge r z a0 ∧
  (∀ x x' y y', M.Edge r x y → M.Edge s x x' → M.Edge f y y' → M.Edge r x' y')

-- R is variable (1,3), and variables 1,2 of type 0 are the output pair.
-- Bound variables 4--8 never capture them.
def relEdgeF (i j ri : Nat) : Formula U := .member (.pair (v 0 i) (v 0 j)) (v 1 ri)
def closedF (n z s a a0 f : U) : Formula U :=
  .conj (.seth (v 1 3)) (.conj
    (.forallE 0 4 (.impl (.member (v 0 4) (v 1 3))
      (.existsE 0 5 (.existsE 0 6 (.conj (.equal (v 0 4) (.pair (v 0 5) (v 0 6)))
        (.conj (inF 0 5 n) (inF 0 6 a)))))))
    (.conj (.member (.pair (k 0 z) (k 0 a0)) (v 1 3))
      (.forallE 0 5 (.forallE 0 6 (.forallE 0 7 (.forallE 0 8
        (.impl (relEdgeF 5 7 3) (.impl (edgeF 0 5 6 s)
          (.impl (edgeF 0 7 8 f) (relEdgeF 6 8 3))))))))))

theorem least_rel (n z s a a0 f : U) : ∃ r, M.GSpec r (fun x y =>
    M.mem x n ∧ M.mem y a ∧ ∀ q, M.ClosedRel n z s a a0 f q → M.Edge q x y) := by
  apply M.makeGraph 0 (.conj (inF 0 1 n) (.conj (inF 0 2 a)
    (.forallE 1 3 (.impl (closedF n z s a a0 f) (relEdgeF 1 2 3)))))
  intro w; simp [ClosedRel, closedF, relEdgeF, graphF, Edge, Formula.eval, Term.eval, put, v, k, inF, edgeF]

theorem generated_rel (z s a0 f r : U) : ∃ q, M.GSpec q (fun x y =>
    (x = z ∧ y = a0) ∨ ∃ x' y', M.Edge r x' y' ∧ M.Edge s x' x ∧ M.Edge f y' y) := by
  apply M.makeGraph 0 (.disj (.conj (.equal (v 0 1) (k 0 z)) (.equal (v 0 2) (k 0 a0)))
    (.existsE 0 3 (.existsE 0 4 (.conj (edgeF 0 3 4 r)
      (.conj (edgeF 0 3 1 s) (edgeF 0 4 2 f))))))
  intro w; strat

theorem good_fibers (n r : U) : ∃ i, M.Spec i (fun x => M.mem x n ∧
    ∃ y, M.Edge r x y ∧ ∀ y', M.Edge r x y' → y' = y) := by
  apply M.makeSet 0 (.conj (inF 0 0 n) (.existsE 0 1 (.conj (edgeF 0 0 1 r)
    (.forallE 0 2 (.impl (edgeF 0 0 2 r) (.equal (v 0 2) (v 0 1)))))))
  intro x; strat

theorem agreement_set (n r h : U) : ∃ i, M.Spec i (fun x => M.mem x n ∧
    ∃ y, M.Edge r x y ∧ M.Edge h x y) := by
  apply M.makeSet 0 (.conj (inF 0 0 n) (.existsE 0 1
    (.conj (edgeF 0 0 1 r) (edgeF 0 0 1 h))))
  intro x; strat

def Recursor (n z s a a0 f r : U) : Prop := M.MapOn n a r ∧ M.Edge r z a0 ∧
  ∀ x x' y y', M.Edge r x y → M.Edge s x x' → M.Edge f y y' → M.Edge r x' y'

-- Point form of the NNO universal property: the map 1 -> A is identified
-- with its value a0, as justified by the singleton terminal-object proof.
def NNO (n z s : U) : Prop := M.Obj n ∧ M.mem z n ∧ M.MapOn n n s ∧
  ∀ a a0 f, M.Obj a → M.mem a0 a → M.MapOn a a f →
    ∃ r, M.Recursor n z s a a0 f r ∧ ∀ h, M.Recursor n z s a a0 f h → h = r

theorem recursion {n z s a a0 f : U} (pn : M.PeanoObject n z s)
    (ha0 : M.mem a0 a) (fm : M.MapOn a a f) :
    ∃ r, M.Recursor n z s a a0 f r ∧ ∀ h, M.Recursor n z s a a0 f h → h = r := by
  obtain ⟨r,hr⟩ := M.least_rel n z s a a0 f
  have re := M.edge_spec hr
  have rb : M.Edge r z a0 := (re z a0).mpr ⟨pn.zero,ha0,fun q hq => hq.2.2.1⟩
  have rs : ∀ x x' y y', M.Edge r x y → M.Edge s x x' → M.Edge f y y' → M.Edge r x' y' := by
    intro x x' y y' h hs hf
    refine (re x' y').mpr ⟨(M.bounds pn.succ hs).2,(M.bounds fm hf).2,?_⟩
    intro q hq
    exact hq.2.2.2 x x' y y' (((re x y).mp h).2.2 q hq) hs hf
  obtain ⟨q,hq⟩ := M.generated_rel z s a0 f r
  have qe := M.edge_spec hq
  have qr : ∀ x y, M.Edge q x y → M.Edge r x y := by
    intro x y h
    rcases (qe x y).mp h with ⟨rfl,rfl⟩ | ⟨x',y',hr',hs',hf'⟩
    · exact rb
    · exact rs x' x y' y hr' hs' hf'
  have qc : M.ClosedRel n z s a a0 f q := by
    refine ⟨hq.1,?_,(qe z a0).mpr (Or.inl ⟨rfl,rfl⟩),?_⟩
    · intro w hw
      obtain ⟨x,y,he,h⟩ := (hq.2 w).mp hw
      have b := (re x y).mp (qr x y ((qe x y).mpr h))
      exact ⟨x,y,he,b.1,b.2.1⟩
    · intro x x' y y' h hs hf
      exact (qe x' y').mpr (Or.inr ⟨x,y,qr x y h,hs,hf⟩)
  have decomp : ∀ x y, M.Edge r x y →
      (x = z ∧ y = a0) ∨ ∃ x' y', M.Edge r x' y' ∧ M.Edge s x' x ∧ M.Edge f y' y := by
    intro x y h
    exact (qe x y).mp (((re x y).mp h).2.2 q qc)
  obtain ⟨i,hi⟩ := M.good_fibers n r
  have ins : M.Sub i n := fun {_} h => ((hi.2 _).mp h).1
  have iz : M.mem z i := by
    refine (hi.2 z).mpr ⟨pn.zero,a0,rb,?_⟩
    intro y hy
    rcases decomp z y hy with ⟨_,eq⟩ | ⟨x',y',_,hs',_⟩
    · exact eq
    · exact False.elim (pn.no_pred x' hs')
  have istep : ∀ x x', M.mem x i → M.Edge s x x' → M.mem x' i := by
    intro x x' hx hs
    obtain ⟨_,y,hy,uniq⟩ := (hi.2 x).mp hx
    obtain ⟨y',_,hf⟩ := fm.total y ((re x y).mp hy).2.1
    refine (hi.2 x').mpr ⟨(M.bounds pn.succ hs).2,y',rs x x' y y' hy hs hf,?_⟩
    intro w hw
    rcases decomp x' w hw with ⟨eq,_⟩ | ⟨p,v,hp,hps,hvf⟩
    · subst x'; exact False.elim (pn.no_pred x hs)
    · have ep := pn.inj hps hs
      subst p
      have ev := uniq v hp
      subst v
      exact fm.single hvf hf
  have ni : M.Sub n i := pn.induction i hi.1 ins iz istep
  have rm : M.MapOn n a r := by
    refine ⟨hr.1,?_,?_,?_⟩
    · intro w hw
      obtain ⟨x,y,he,h⟩ := (hr.2 w).mp hw
      exact ⟨x,y,he,h.1,h.2.1⟩
    · intro x hx
      obtain ⟨_,y,hy,_⟩ := (hi.2 x).mp (ni hx)
      exact ⟨y,((re x y).mp hy).2.1,hy⟩
    · intro x y y' hy hy'
      obtain ⟨_,w,_,uniq⟩ := (hi.2 x).mp (ni ((re x y).mp hy).1)
      exact (uniq y hy).trans (uniq y' hy').symm
  refine ⟨r,⟨rm,rb,rs⟩,?_⟩
  intro h hh
  obtain ⟨j,hj⟩ := M.agreement_set n r h
  have jn : M.Sub j n := fun {_} h => ((hj.2 _).mp h).1
  have jz : M.mem z j := (hj.2 z).mpr ⟨pn.zero,a0,rb,hh.2.1⟩
  have js : ∀ x x', M.mem x j → M.Edge s x x' → M.mem x' j := by
    intro x x' hx hs
    obtain ⟨_,y,hy,hyh⟩ := (hj.2 x).mp hx
    obtain ⟨y',_,hf⟩ := fm.total y (M.bounds rm hy).2
    exact (hj.2 x').mpr ⟨(M.bounds pn.succ hs).2,y',rs x x' y y' hy hs hf,
      hh.2.2 x x' y y' hyh hs hf⟩
  have nj := pn.induction j hj.1 jn jz js
  apply M.map_ext hh.1 rm
  intro x y
  constructor
  · intro hy
    obtain ⟨_,w,hrw,hhw⟩ := (hj.2 x).mp (nj (M.bounds hh.1 hy).1)
    have eq := hh.1.single hy hhw
    subst y; exact hrw
  · intro hy
    obtain ⟨_,w,hrw,hhw⟩ := (hj.2 x).mp (nj (M.bounds rm hy).1)
    have eq := rm.single hy hrw
    subst y; exact hhw

theorem natural_numbers_object : ∃ n z s, M.NNO n z s := by
  obtain ⟨n,z,s,pn⟩ := M.peano_object
  refine ⟨n,z,s,pn.obj,pn.zero,pn.succ,?_⟩
  intro a a0 f ha ha0 fm
  exact M.recursion pn ha0 fm

-- Named aggregate endpoint for the four additions. The elementary-topos
-- assertion itself (in particular PR's power-object universal property) is
-- not part of this endpoint: the four additions are independent of that proof.
def BooleanSubobjects : Prop := ∀ a i, M.Obj a → M.isSet i → M.Sub i a →
  ∃ j, M.Obj j ∧ M.Sub j a ∧
    (∀ x, M.mem x i → M.mem x j → False) ∧
    (∀ x, M.mem x a → M.mem x i ∨ M.mem x j)

def FourProperties : Prop :=
  (∃ n z s, M.NNO n z s) ∧ M.BooleanSubobjects ∧
  (∃ zero one, M.Initial zero ∧ M.Terminal one ∧ M.Generator one ∧
    (∀ g, ¬ M.MapOn one zero g)) ∧ M.CategoricalChoice

theorem four_properties (ac : M.AmbientChoice) : M.FourProperties := by
  exact ⟨M.natural_numbers_object,fun a i ha hi hs => M.boolean_subsets ha hi hs,
    M.well_pointed,M.choice_forward ac⟩

-- Exact criterion for the aggregate: Choice is the only extra hypothesis.
theorem four_properties_iff_choice : M.FourProperties ↔ M.AmbientChoice := by
  constructor
  · intro h; exact M.choice_backward h.2.2.2
  · exact M.four_properties

end Theory
end NFUETCS

#print axioms NFUETCS.Theory.natural_numbers_object
#print axioms NFUETCS.Theory.boolean_subsets
#print axioms NFUETCS.Theory.well_pointed
#print axioms NFUETCS.Theory.choice_iff
#print axioms NFUETCS.Theory.four_properties_iff_choice

#print axioms NFUETCS.Theory.four_properties
