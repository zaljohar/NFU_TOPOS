import Holmes.PureSource

/-! An independent proposed first-order encoding of TARGET-v1.md.
All object, arrow, evaluation and categorical test variables range over the
actual NFU carrier. No RankData, Recovered, Lean functions as arrows, or
semantic ETCS predicate appears in this encoding. Every abbreviation below
expands to NFUFormula (equality, membership, sethood, false, implication,
universal quantification). Adequacy against the frozen text and existing
model package still needs proof; this module is not a new verified freeze. -/
namespace Holmes.ReferenceTargetSyntax
open Holmes.ModelTheory.ZCSourceSyntax.Relational

/-- Fresh-name builder for the finite first-order formulas below. At each
    binder n, all live free indices must be below n. Separate branches may
    reuse bound names, since their scopes are disjoint. -/
abbrev Form := Nat → NFUFormula

def eqF (a b : Nat) : Form := fun _ => .eq a b
def memF (a b : Nat) : Form := fun _ => .mem a b
def setF (a : Nat) : Form := fun _ => .set a
def negF (p : Form) : Form := fun n => neg (p n)
def andF (p q : Form) : Form := fun n => conj (p n) (q n)
def orF (p q : Form) : Form := fun n => disj (p n) (q n)
def impF (p q : Form) : Form := fun n => .imp (p n) (q n)
def iffF (p q : Form) : Form := fun n => iff (p n) (q n)
def allF (f : Nat → Form) : Form := fun n => .all n (f n (n+1))
def exF (f : Nat → Form) : Form := fun n => ex n (f n (n+1))
local infixr:35 " ⋏ " => andF
local infixr:34 " ⋎ " => orF
local infixr:30 " ⟹ " => impF
local infixr:25 " ⟺ " => iffF

/-- Membership-defined pairs must be sets, including the degenerate
    singleton case. This prevents empty urelements from being used as
    extensional representatives. -/
def UPair (a b p : Nat) : Form := setF p ⋏ allF (fun x => memF x p ⟺ (eqF x a ⋎ eqF x b))
def Single (a p : Nat) : Form := UPair a a p
def Pair (a b p : Nat) : Form := exF fun s => exF fun t => UPair a a s ⋏ UPair a b t ⋏ UPair s t p
def Edge (g a b : Nat) : Form := exF fun p => Pair a b p ⋏ memF p g
def Sub (a b : Nat) : Form := setF a ⋏ allF (fun x => memF x a ⟹ memF x b)
def Empty (a : Nat) : Form := setF a ⋏ allF (fun x => negF (memF x a))

def MapOn (a b g : Nat) : Form :=
  setF a ⋏ setF b ⋏ setF g ⋏
  allF (fun p => memF p g ⟹ exF (fun x => exF (fun y => memF x a ⋏ memF y b ⋏ Pair x y p))) ⋏
  allF (fun x => memF x a ⟹ exF (fun y => memF y b ⋏ Edge g x y ⋏
    allF (fun z => Edge g x z ⟹ eqF z y)))
def Injective (g : Nat) : Form := allF fun x => allF fun y => allF fun z =>
  Edge g x z ⋏ Edge g y z ⟹ eqF x y

def Endo (i s sall : Nat) : Form :=
  setF i ⋏ allF (fun u => memF u i ⟺ exF (fun x => Single x u)) ⋏
  MapOn i sall s ⋏ Injective s ⋏
  allF (fun a => setF a ⟹ allF (fun c =>
    (exF (fun u => Single a u ⋏ Edge s u c)) ⟹
    allF (fun y => memF y c ⟺ exF (fun x => memF x a ⋏ exF (fun u => Single x u ⋏ Edge s u y)))))

def Obj (s a : Nat) : Form := setF a ⋏ exF (fun x => exF (fun u => Single x u ⋏ Edge s u a))
def Hom (s a b g : Nat) : Form := Obj s a ⋏ Obj s b ⋏ MapOn a b g

def RecMem (s x y : Nat) : Form := exF fun u => exF fun c => Single y u ⋏ Edge s u c ⋏ memF x c

def RecoveryGraph (s e : Nat) : Form := setF e ⋏
  allF (fun p => memF p e ⟺ exF (fun x => exF (fun y => Pair x y p ⋏ RecMem s x y)))

def Universal (v : Nat) : Form := setF v ⋏ allF (fun x => memF x v)
def AllSets (a : Nat) : Form := setF a ⋏ allF (fun x => memF x a ⟺ setF x)
def AllObjects (s o : Nat) : Form := setF o ⋏ allF (fun a => memF a o ⟺ Obj s a)
def LargeSets (s o sall v : Nat) : Form :=
  AllObjects s o ⋏ AllSets sall ⋏ Universal v ⋏
  Obj s o ⋏ memF o o ⋏ Obj s sall ⋏ memF sall o ⋏
  allF (fun a => setF a ⋏ allF (fun x => memF x a ⟹ setF x) ⟹ Obj s a) ⋏
  allF (fun a => allF (fun x => Single x a ⟹ Obj s a)) ⋏
  allF (fun a => allF (fun b => Obj s a ⋏ Sub b a ⟹ Obj s b)) ⋏
  negF (Obj s v) ⋏ allF (fun x => memF x v ⟺ exF (fun a => memF a o ⋏ memF x a))

/-! Actual ambient graph composition. `Comp f g h` means h = g ∘ f.
`Comm f g k l` compares the two composites without a hidden function
symbol; the separate category-laws sentence supplies exact graph codes. -/
def CompEdge (f g x z : Nat) : Form := exF (fun y => Edge f x y ⋏ Edge g y z)
def Comp (f g h : Nat) : Form := allF fun x => allF fun z => Edge h x z ⟺ CompEdge f g x z
def Comm (f g k l : Nat) : Form := allF fun x => allF fun z => CompEdge f g x z ⟺ CompEdge k l x z

def Id (a f : Nat) : Form := allF fun x => allF fun y => Edge f x y ⟺ (memF x a ⋏ eqF x y)
def GraphCategory (s : Nat) : Form :=
  allF (fun a => Obj s a ⟹ exF (fun f => Hom s a a f ⋏ Id a f ⋏
    allF (fun g => Hom s a a g ⋏ Id a g ⟹ eqF g f))) ⋏
  allF (fun a => allF (fun b => allF (fun c => allF (fun f => allF (fun g =>
    Hom s a b f ⋏ Hom s b c g ⟹ exF (fun h => Hom s a c h ⋏ Comp f g h ⋏
      allF (fun k => Hom s a c k ⋏ Comp f g k ⟹ eqF k h)))))))

def Initial (s z : Nat) : Form := Obj s z ⋏ allF (fun a => Obj s a ⟹
  exF (fun f => Hom s z a f ⋏ allF (fun g => Hom s z a g ⟹ eqF g f)))
def Terminal (s t : Nat) : Form := Obj s t ⋏ allF (fun a => Obj s a ⟹
  exF (fun f => Hom s a t f ⋏ allF (fun g => Hom s a t g ⟹ eqF g f)))

def Product (s a b p l r : Nat) : Form :=
  Hom s p a l ⋏ Hom s p b r ⋏
  allF (fun c => allF (fun f => allF (fun g => Hom s c a f ⋏ Hom s c b g ⟹
    exF (fun h => Hom s c p h ⋏ Comp h l f ⋏ Comp h r g ⋏
      allF (fun k => Hom s c p k ⋏ Comp k l f ⋏ Comp k r g ⟹ eqF k h)))))
def Products (s : Nat) : Form := allF fun a => allF fun b => Obj s a ⋏ Obj s b ⟹
  exF (fun p => exF (fun l => exF (fun r => Product s a b p l r)))

def Equalizer (s a b f g e i : Nat) : Form := Hom s e a i ⋏ Comm i f i g ⋏
  allF (fun c => allF (fun h => Hom s c a h ⋏ Comm h f h g ⟹
    exF (fun k => Hom s c e k ⋏ Comp k i h ⋏
      allF (fun l => Hom s c e l ⋏ Comp l i h ⟹ eqF l k))))
def Equalizers (s : Nat) : Form := allF fun a => allF fun b => allF fun f => allF fun g =>
  Hom s a b f ⋏ Hom s a b g ⟹ exF (fun e => exF (fun i => Equalizer s a b f g e i))

/-- This exponential uses an arbitrary product witness, not a chosen
    literal set of function codes. All test products and arrows are actual
    ambient codes. The auxiliary map u is g×id characterized by its legs. -/
def Transpose (s a b e p l r ev c q lc rc f g : Nat) : Form :=
  Hom s c e g ⋏ exF (fun u => Hom s q p u ⋏ Comm u l lc g ⋏ Comp u r rc ⋏ Comp u ev f)
def Exponential (s a b e p l r ev : Nat) : Form :=
  Product s e a p l r ⋏ Hom s p b ev ⋏
  allF (fun c => allF (fun q => allF (fun lc => allF (fun rc => allF (fun f =>
    Product s c a q lc rc ⋏ Hom s q b f ⟹
    exF (fun g => Transpose s a b e p l r ev c q lc rc f g ⋏
      allF (fun k => Transpose s a b e p l r ev c q lc rc f k ⟹ eqF k g)))))))
def Exponentials (s : Nat) : Form := allF fun a => allF fun b => Obj s a ⋏ Obj s b ⟹
  exF (fun e => exF (fun p => exF (fun l => exF (fun r => exF (fun ev => Exponential s a b e p l r ev)))))

def Mono (s a b m : Nat) : Form := Hom s a b m ⋏
  allF (fun c => allF (fun f => allF (fun g => Hom s c a f ⋏ Hom s c a g ⋏ Comm f m g m ⟹ eqF f g)))
def Epi (s a b m : Nat) : Form := Hom s a b m ⋏
  allF (fun c => allF (fun f => allF (fun g => Hom s b c f ⋏ Hom s b c g ⋏ Comm m f m g ⟹ eqF f g)))

def TruthPullback (s t omega truth a b m chi : Nat) : Form :=
  Hom s b omega chi ⋏
  allF (fun leg => Hom s a t leg ⟹ Comm m chi leg truth) ⋏
  allF (fun c => allF (fun h => allF (fun leg => Hom s c b h ⋏ Hom s c t leg ⋏ Comm h chi leg truth ⟹
    exF (fun u => Hom s c a u ⋏ Comp u m h ⋏
      allF (fun v => Hom s c a v ⋏ Comp v m h ⟹ eqF v u)))))
def Classifier (s t : Nat) : Form := exF fun omega => exF fun truth => Hom s t omega truth ⋏
  allF (fun a => allF (fun b => allF (fun m => Mono s a b m ⟹
    exF (fun chi => TruthPullback s t omega truth a b m chi ⋏
      allF (fun psi => TruthPullback s t omega truth a b m psi ⟹ eqF psi chi)))))

def Generator (s t : Nat) : Form := allF fun a => allF fun b => allF fun f => allF fun g =>
  Hom s a b f ⋏ Hom s a b g ⋏ allF (fun p => Hom s t a p ⟹ Comm p f p g) ⟹ eqF f g

def NNO (s t : Nat) : Form := exF fun n => exF fun z => exF fun succ => Hom s t n z ⋏ Hom s n n succ ⋏
  allF (fun a => allF (fun p => allF (fun f => Hom s t a p ⋏ Hom s a a f ⟹
    exF (fun g => Hom s n a g ⋏ Comp z g p ⋏ Comm succ g g f ⋏
      allF (fun h => Hom s n a h ⋏ Comp z h p ⋏ Comm succ h h f ⟹ eqF h g)))))
def SplitEpis (s : Nat) : Form := allF fun a => allF fun b => allF fun f => Epi s a b f ⟹
  exF (fun g => Hom s b a g ⋏ allF (fun x => allF (fun y => CompEdge g f x y ⟺ (memF x b ⋏ eqF x y))))

def ETCS (s : Nat) : Form := GraphCategory s ⋏ exF (fun z => exF (fun t =>
  Initial s z ⋏ Terminal s t ⋏ Products s ⋏ Equalizers s ⋏ Exponentials s ⋏
  Classifier s t ⋏ Generator s t ⋏ negF (exF (fun f => Hom s t z f)) ⋏ NNO s t ⋏ SplitEpis s))

/-- All reconstruction and category properties use the SAME S. -/
def reconstructionSentence : NFUFormula := (exF fun i => exF fun s => exF fun e =>
  exF fun o => exF fun sall => exF fun v =>
  Endo i s sall ⋏ RecoveryGraph s e ⋏ LargeSets s o sall v ⋏ ETCS s) 0

def membershipSethood : NFUFormula := (allF fun x => allF fun a => memF x a ⟹ setF a) 0
def extensionality : NFUFormula := (allF fun a => allF fun b => setF a ⋏ setF b ⋏
  allF (fun x => memF x a ⟺ memF x b) ⟹ eqF a b) 0

def infinity : NFUFormula := (exF fun a => exF fun z => exF fun f => MapOn a a f ⋏ memF z a ⋏
  Injective f ⋏ allF (fun x => negF (Edge f x z))) 0

def choice : NFUFormula := (allF fun fam => setF fam ⋏
  allF (fun a => memF a fam ⟹ setF a ⋏ exF (fun x => memF x a)) ⋏
  allF (fun a => allF (fun b => allF (fun x => memF a fam ⋏ memF b fam ⋏ memF x a ⋏ memF x b ⟹ eqF a b))) ⟹
  exF (fun selected => setF selected ⋏
    allF (fun x => memF x selected ⟹ exF (fun a => memF a fam ⋏ memF x a)) ⋏
    allF (fun a => memF a fam ⟹ exF (fun x => memF x a ⋏ memF x selected ⋏
      allF (fun y => memF y a ⋏ memF y selected ⟹ eqF y x))))) 0

/-- A stratification respects lexical binders, rather than incorrectly
    demanding the same type for distinct shadowing occurrences. On an
    alpha-freshened formula this agrees with a single type per name. -/
def LexStrat (τ : Nat → Nat) : NFUFormula → Prop
  | .eq i j => τ i = τ j
  | .mem i j => τ j = τ i + 1
  | .set _ => True
  | .bot => True
  | .imp p q => LexStrat τ p ∧ LexStrat τ q
  | .all i p => ∃ k, LexStrat (put τ i k) p

def nameMax : NFUFormula → Nat
  | .eq i j | .mem i j => max i j
  | .set i => i
  | .bot => 0
  | .imp p q => max (nameMax p) (nameMax q)
  | .all i p => max i (nameMax p)

def comprehension (φ : NFUFormula) : NFUFormula :=
  let a := nameMax φ + 1
  let body := ex a (conj (.set a) (.all 0 (iff (.mem 0 a) φ)))
  (List.range (nameMax φ + 1)).foldr (fun i p => .all i p) body

/-- Candidate reference encoding. Unlike the semantic package, this is an
    explicit first-order sentence family. The separate lexical freshening
    proof and model-satisfaction comparison are not yet supplied. -/
inductive TargetAxiom : NFUFormula → Prop where
  | ext : TargetAxiom extensionality
  | sethood : TargetAxiom membershipSethood
  | infinity : TargetAxiom infinity
  | choice : TargetAxiom choice
  | comprehension (φ : NFUFormula) (h : ∃ τ, LexStrat τ φ) : TargetAxiom (comprehension φ)
  | reconstruction : TargetAxiom reconstructionSentence

end Holmes.ReferenceTargetSyntax
