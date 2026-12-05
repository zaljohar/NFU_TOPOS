import Holmes.IndependentReconstruction

/-! The frozen clauses read on an arbitrary nonempty membership and sethood
structure. Pairing is a relation defined by its exact members. -/
namespace Holmes.ArbitraryReference

open ReferenceTargetSyntax Syntactic IndependentReference
open ModelTheory.ZCSourceSyntax.Relational
open RankData (put_here put_elsewhere)

universe u
variable {U : Type u} (E : U → U → Prop) (S : U → Prop)
set_option maxHeartbeats 5000000

def Unordered (a b p : U) : Prop := S p ∧ PairSet E p a b

def Kuratowski (a b p : U) : Prop :=
  ∃ x y, Unordered E S a a x ∧ Unordered E S a b y ∧ Unordered E S x y p

def AEdge (g a b : U) : Prop := ∃ p, Kuratowski E S a b p ∧ E p g

def MapGraph (a b g : U) : Prop :=
  S a ∧ S b ∧ S g ∧
  (∀ p, E p g → ∃ x y, E x a ∧ E y b ∧ Kuratowski E S x y p) ∧
  ∀ x, E x a → ∃ y, E y b ∧ AEdge E S g x y ∧
    ∀ z, AEdge E S g x z → z = y

def AObj (s a : U) : Prop := S a ∧ ∃ x w, Unordered E S x x w ∧ AEdge E S s w a

def AHom (s a b f : U) : Prop := AObj E S s a ∧ AObj E S s b ∧ MapGraph E S a b f

def AComp (f g h : U) : Prop := ∀ x z : U,
  AEdge E S h x z ↔ ∃ y : U, AEdge E S f x y ∧ AEdge E S g y z

def AComm (f g k l : U) : Prop := ∀ x z : U,
  (∃ y : U, AEdge E S f x y ∧ AEdge E S g y z) ↔
  (∃ y : U, AEdge E S k x y ∧ AEdge E S l y z)

def AId (a f : U) : Prop := ∀ x y : U,
  AEdge E S f x y ↔ E x a ∧ x = y

theorem reference_upair (ρ : Val U) (a b p n : Nat) (ha : a < n) (hb : b < n) (hp : p < n) :
    eval E S ρ (UPair a b p n) ↔ Unordered E S (ρ a) (ρ b) (ρ p) := by
  simp (disch := omega) only [UPair,Unordered,PairSet,
    allF,exF,andF,orF,impF,iffF,setF,memF,eqF,eval_ex,eval_conj,eval_disj,eval_iff,eval,put_here,put_elsewhere]

theorem reference_single (ρ : Val U) (a p n : Nat) (ha : a < n) (hp : p < n) :
    eval E S ρ (Single a p n) ↔ Unordered E S (ρ a) (ρ a) (ρ p) := by
  simp (disch := omega) only [Single,reference_upair,
    allF,exF,andF,orF,impF,iffF,setF,memF,eqF,eval_ex,eval_conj,eval_disj,eval_iff,eval,put_here,put_elsewhere]

theorem reference_pair (ρ : Val U) (a b p n : Nat) (ha : a < n) (hb : b < n) (hp : p < n) :
    eval E S ρ (Pair a b p n) ↔ Kuratowski E S (ρ a) (ρ b) (ρ p) := by
  simp (disch := omega) only [Pair,Kuratowski,reference_upair,
    allF,exF,andF,orF,impF,iffF,setF,memF,eqF,eval_ex,eval_conj,eval_disj,eval_iff,eval,put_here,put_elsewhere]

theorem reference_edge (ρ : Val U) (g a b n : Nat) (hg : g < n) (ha : a < n) (hb : b < n) :
    eval E S ρ (Edge g a b n) ↔ AEdge E S (ρ g) (ρ a) (ρ b) := by
  simp (disch := omega) only [Edge,AEdge,reference_pair,
    allF,exF,andF,orF,impF,iffF,setF,memF,eqF,eval_ex,eval_conj,eval_disj,eval_iff,eval,put_here,put_elsewhere]

theorem reference_mapOn (ρ : Val U) (a b g n : Nat) (ha : a < n) (hb : b < n) (hg : g < n) :
    eval E S ρ (MapOn a b g n) ↔ MapGraph E S (ρ a) (ρ b) (ρ g) := by
  simp (disch := omega) only [MapOn,MapGraph,reference_pair,reference_edge,
    allF,exF,andF,orF,impF,iffF,setF,memF,eqF,eval_ex,eval_conj,eval_disj,eval_iff,eval,put_here,put_elsewhere]

theorem reference_obj_raw (ρ : Val U) (s a n : Nat) (hs : s < n) (ha : a < n) :
    eval E S ρ (Obj s a n) ↔ AObj E S (ρ s) (ρ a) := by
  simp (disch := omega) only [Obj,AObj,reference_single,reference_edge,
    allF,exF,andF,orF,impF,iffF,setF,memF,eqF,eval_ex,eval_conj,eval_disj,eval_iff,eval,put_here,put_elsewhere]

theorem reference_hom_raw (ρ : Val U) (s a b f n : Nat) (hs : s < n) (ha : a < n) (hb : b < n) (hf : f < n) :
    eval E S ρ (Hom s a b f n) ↔ AHom E S (ρ s) (ρ a) (ρ b) (ρ f) := by
  simp (disch := omega) only [Hom,AHom,reference_obj_raw,reference_mapOn,
    allF,exF,andF,orF,impF,iffF,setF,memF,eqF,eval_ex,eval_conj,eval_disj,eval_iff,eval,put_here,put_elsewhere]

theorem reference_comp (ρ : Val U) (f g h n : Nat)
    (hf : f < n) (hg : g < n) (hh : h < n) :
    eval E S ρ (Comp f g h n) ↔ AComp E S (ρ f) (ρ g) (ρ h) := by
  simp (disch := omega) only [Comp,CompEdge,AComp,AEdge,allF,exF,andF,iffF,
    eval_iff,eval_ex,eval_conj,reference_edge E S,eval,put_here,put_elsewhere]

theorem reference_comm (ρ : Val U) (f g k l n : Nat)
    (hf : f < n) (hg : g < n) (hk : k < n) (hl : l < n) :
    eval E S ρ (Comm f g k l n) ↔ AComm E S (ρ f) (ρ g) (ρ k) (ρ l) := by
  simp (disch := omega) only [Comm,CompEdge,AComm,AEdge,allF,exF,andF,iffF,
    eval_iff,eval_ex,eval_conj,reference_edge E S,eval,put_here,put_elsewhere]

theorem reference_id (ρ : Val U) (a f n : Nat) (ha : a < n) (hf : f < n) :
    eval E S ρ (Id a f n) ↔ AId E S (ρ a) (ρ f) := by
  simp (disch := omega) only [ReferenceTargetSyntax.Id,AId,AEdge,allF,andF,iffF,memF,eqF,eval_iff,
    eval_conj,reference_edge E S,eval,put_here,put_elsewhere]

def AGraphCategory (s : U) : Prop :=
  (∀ a, AObj E S s a → ∃ f, AHom E S s a a f ∧ AId E S a f ∧
    ∀ g, AHom E S s a a g ∧ AId E S a g → g = f) ∧
  (∀ a b c f g, AHom E S s a b f ∧ AHom E S s b c g →
    ∃ h, AHom E S s a c h ∧ AComp E S f g h ∧
      ∀ k, AHom E S s a c k ∧ AComp E S f g k → k = h)

def AInitial (s z : U) : Prop := AObj E S s z ∧ ∀ a, AObj E S s a →
  ∃ f, AHom E S s z a f ∧ ∀ g, AHom E S s z a g → g = f

def ATerminal (s t : U) : Prop := AObj E S s t ∧ ∀ a, AObj E S s a →
  ∃ f, AHom E S s a t f ∧ ∀ g, AHom E S s a t g → g = f

def AProduct (s a b p l r : U) : Prop :=
  AHom E S s p a l ∧ AHom E S s p b r ∧
    ∀ c f g, AHom E S s c a f ∧ AHom E S s c b g →
      ∃ h, AHom E S s c p h ∧ AComp E S h l f ∧ AComp E S h r g ∧
        ∀ k, AHom E S s c p k ∧ AComp E S k l f ∧ AComp E S k r g → k = h

def AProducts (s : U) : Prop := ∀ a b, AObj E S s a ∧ AObj E S s b →
  ∃ p l r, AProduct E S s a b p l r

def AEqualizer (s a b f g e i : U) : Prop := AHom E S s e a i ∧ AComm E S i f i g ∧
  ∀ c h, AHom E S s c a h ∧ AComm E S h f h g →
    ∃ k, AHom E S s c e k ∧ AComp E S k i h ∧
      ∀ l, AHom E S s c e l ∧ AComp E S l i h → l = k

def AEqualizers (s : U) : Prop := ∀ a b f g, AHom E S s a b f ∧ AHom E S s a b g →
  ∃ e i, AEqualizer E S s a b f g e i

def ATranspose (s a b e p l r ev c q lc rc f g : U) : Prop :=
  AHom E S s c e g ∧ ∃ u, AHom E S s q p u ∧ AComm E S u l lc g ∧ AComp E S u r rc ∧ AComp E S u ev f

def AExponential (s a b e p l r ev : U) : Prop := AProduct E S s e a p l r ∧ AHom E S s p b ev ∧
  ∀ c q lc rc f, AProduct E S s c a q lc rc ∧ AHom E S s q b f →
    ∃ g, ATranspose E S s a b e p l r ev c q lc rc f g ∧
      ∀ k, ATranspose E S s a b e p l r ev c q lc rc f k → k = g

def AExponentials (s : U) : Prop := ∀ a b, AObj E S s a ∧ AObj E S s b →
  ∃ e p l r ev, AExponential E S s a b e p l r ev

def AMono (s a b m : U) : Prop := AHom E S s a b m ∧
  ∀ c f g, AHom E S s c a f ∧ AHom E S s c a g ∧ AComm E S f m g m → f = g

def AEpi (s a b m : U) : Prop := AHom E S s a b m ∧
  ∀ c f g, AHom E S s b c f ∧ AHom E S s b c g ∧ AComm E S m f m g → f = g

def ATruthPullback (s t omega truth a b m chi : U) : Prop := AHom E S s b omega chi ∧
  (∀ leg, AHom E S s a t leg → AComm E S m chi leg truth) ∧
  (∀ c h leg, AHom E S s c b h ∧ AHom E S s c t leg ∧ AComm E S h chi leg truth →
    ∃ u, AHom E S s c a u ∧ AComp E S u m h ∧
      ∀ v, AHom E S s c a v ∧ AComp E S v m h → v = u)

def AClassifier (s t : U) : Prop := ∃ omega truth, AHom E S s t omega truth ∧
  ∀ a b m, AMono E S s a b m → ∃ chi, ATruthPullback E S s t omega truth a b m chi ∧
    ∀ psi, ATruthPullback E S s t omega truth a b m psi → psi = chi

def AGenerator (s t : U) : Prop := ∀ a b f g, AHom E S s a b f ∧ AHom E S s a b g ∧
  (∀ p, AHom E S s t a p → AComm E S p f p g) → f = g

def ANNO (s t : U) : Prop := ∃ n z succ, AHom E S s t n z ∧ AHom E S s n n succ ∧
  ∀ a p f, AHom E S s t a p ∧ AHom E S s a a f →
    ∃ g, AHom E S s n a g ∧ AComp E S z g p ∧ AComm E S succ g g f ∧
      ∀ h, AHom E S s n a h ∧ AComp E S z h p ∧ AComm E S succ h h f → h = g

def ASplitEpis (s : U) : Prop := ∀ a b f, AEpi E S s a b f →
  ∃ g, AHom E S s b a g ∧ ∀ x y : U,
    (∃ w : U, AEdge E S g x w ∧ AEdge E S f w y) ↔ E x b ∧ x = y

def AETCS (s : U) : Prop := AGraphCategory E S s ∧ ∃ z t,
  AInitial E S s z ∧ ATerminal E S s t ∧ AProducts E S s ∧ AEqualizers E S s ∧ AExponentials E S s ∧
  AClassifier E S s t ∧ AGenerator E S s t ∧ (¬ ∃ f, AHom E S s t z f) ∧ ANNO E S s t ∧ ASplitEpis E S s

/-! Local rewrite proofs. Each call preserves the fresh-index discipline.
Keep the graph and object equivalences opaque; they have been proved at the
atomic level in ReferenceRelations and ReferenceGraphAdequacy. -/

theorem ref_graphcategory (ρ : Val U) (s n : Nat)
    (hs : s < n) :
    eval E S ρ (GraphCategory s n) ↔ AGraphCategory E S (ρ s) := by
  simp (config := { maxSteps := 100000 }) (disch := omega) only [GraphCategory, AGraphCategory, allF, exF, andF, orF, impF, iffF, negF,
    eqF, memF, setF, eval_conj, eval_ex, eval_iff, eval_disj, eval_neg,
    reference_obj_raw E S, reference_hom_raw E S, reference_id E S, reference_comp E S, eval, put_here,put_elsewhere]

theorem ref_initial (ρ : Val U) (s z n : Nat)
    (hs : s < n) (hz : z < n) :
    eval E S ρ (Initial s z n) ↔ AInitial E S (ρ s) (ρ z) := by
  simp (config := { maxSteps := 100000 }) (disch := omega) only [Initial, AInitial, allF, exF, andF, orF, impF, iffF, negF,
    eqF, memF, setF, eval_conj, eval_ex, eval_iff, eval_disj, eval_neg,
    reference_obj_raw E S, reference_hom_raw E S, eval, put_here,put_elsewhere]

theorem ref_terminal (ρ : Val U) (s t n : Nat)
    (hs : s < n) (ht : t < n) :
    eval E S ρ (Terminal s t n) ↔ ATerminal E S (ρ s) (ρ t) := by
  simp (config := { maxSteps := 100000 }) (disch := omega) only [Terminal, ATerminal, allF, exF, andF, orF, impF, iffF, negF,
    eqF, memF, setF, eval_conj, eval_ex, eval_iff, eval_disj, eval_neg,
    reference_obj_raw E S, reference_hom_raw E S, eval, put_here,put_elsewhere]

theorem ref_product (ρ : Val U) (s a b p l r n : Nat)
    (hs : s < n) (ha : a < n) (hb : b < n) (hp : p < n) (hl : l < n) (hr : r < n) :
    eval E S ρ (Product s a b p l r n) ↔ AProduct E S (ρ s) (ρ a) (ρ b) (ρ p) (ρ l) (ρ r) := by
  simp (config := { maxSteps := 100000 }) (disch := omega) only [Product, AProduct, allF, exF, andF, orF, impF, iffF, negF,
    eqF, memF, setF, eval_conj, eval_ex, eval_iff, eval_disj, eval_neg,
    reference_hom_raw E S, reference_comp E S, eval, put_here,put_elsewhere]

theorem ref_products (ρ : Val U) (s n : Nat)
    (hs : s < n) :
    eval E S ρ (Products s n) ↔ AProducts E S (ρ s) := by
  simp (config := { maxSteps := 100000 }) (disch := omega) only [Products, AProducts, allF, exF, andF, orF, impF, iffF, negF,
    eqF, memF, setF, eval_conj, eval_ex, eval_iff, eval_disj, eval_neg,
    reference_obj_raw E S, ref_product E S, eval, put_here,put_elsewhere]

theorem ref_equalizer (ρ : Val U) (s a b f g e i n : Nat)
    (hs : s < n) (ha : a < n) (hb : b < n) (hf : f < n) (hg : g < n) (he : e < n) (hi : i < n) :
    eval E S ρ (Equalizer s a b f g e i n) ↔ AEqualizer E S (ρ s) (ρ a) (ρ b) (ρ f) (ρ g) (ρ e) (ρ i) := by
  simp (config := { maxSteps := 100000 }) (disch := omega) only [Equalizer, AEqualizer, allF, exF, andF, orF, impF, iffF, negF,
    eqF, memF, setF, eval_conj, eval_ex, eval_iff, eval_disj, eval_neg,
    reference_hom_raw E S, reference_comm E S, reference_comp E S, eval, put_here,put_elsewhere]

theorem ref_equalizers (ρ : Val U) (s n : Nat)
    (hs : s < n) :
    eval E S ρ (Equalizers s n) ↔ AEqualizers E S (ρ s) := by
  simp (config := { maxSteps := 100000 }) (disch := omega) only [Equalizers, AEqualizers, allF, exF, andF, orF, impF, iffF, negF,
    eqF, memF, setF, eval_conj, eval_ex, eval_iff, eval_disj, eval_neg,
    reference_hom_raw E S, ref_equalizer E S, eval, put_here,put_elsewhere]

theorem ref_transpose (ρ : Val U) (s a b e p l r ev c q lc rc f g n : Nat)
    (hs : s < n) (ha : a < n) (hb : b < n) (he : e < n) (hp : p < n) (hl : l < n) (hr : r < n) (hev : ev < n) (hc : c < n) (hq : q < n) (hlc : lc < n) (hrc : rc < n) (hf : f < n) (hg : g < n) :
    eval E S ρ (Transpose s a b e p l r ev c q lc rc f g n) ↔ ATranspose E S (ρ s) (ρ a) (ρ b) (ρ e) (ρ p) (ρ l) (ρ r) (ρ ev) (ρ c) (ρ q) (ρ lc) (ρ rc) (ρ f) (ρ g) := by
  simp (config := { maxSteps := 100000 }) (disch := omega) only [Transpose, ATranspose, allF, exF, andF, orF, impF, iffF, negF,
    eqF, memF, setF, eval_conj, eval_ex, eval_iff, eval_disj, eval_neg,
    reference_hom_raw E S, reference_comm E S, reference_comp E S, eval, put_here,put_elsewhere]

theorem ref_exponential (ρ : Val U) (s a b e p l r ev n : Nat)
    (hs : s < n) (ha : a < n) (hb : b < n) (he : e < n) (hp : p < n) (hl : l < n) (hr : r < n) (hev : ev < n) :
    eval E S ρ (Exponential s a b e p l r ev n) ↔ AExponential E S (ρ s) (ρ a) (ρ b) (ρ e) (ρ p) (ρ l) (ρ r) (ρ ev) := by
  simp (config := { maxSteps := 100000 }) (disch := omega) only [Exponential, AExponential, allF, exF, andF, orF, impF, iffF, negF,
    eqF, memF, setF, eval_conj, eval_ex, eval_iff, eval_disj, eval_neg,
    ref_product E S, reference_hom_raw E S, ref_transpose E S, eval, put_here,put_elsewhere]

theorem ref_exponentials (ρ : Val U) (s n : Nat)
    (hs : s < n) :
    eval E S ρ (Exponentials s n) ↔ AExponentials E S (ρ s) := by
  simp (config := { maxSteps := 100000 }) (disch := omega) only [Exponentials, AExponentials, allF, exF, andF, orF, impF, iffF, negF,
    eqF, memF, setF, eval_conj, eval_ex, eval_iff, eval_disj, eval_neg,
    reference_obj_raw E S, ref_exponential E S, eval, put_here,put_elsewhere]

theorem ref_mono (ρ : Val U) (s a b m n : Nat)
    (hs : s < n) (ha : a < n) (hb : b < n) (hm : m < n) :
    eval E S ρ (Mono s a b m n) ↔ AMono E S (ρ s) (ρ a) (ρ b) (ρ m) := by
  simp (config := { maxSteps := 100000 }) (disch := omega) only [Mono, AMono, allF, exF, andF, orF, impF, iffF, negF,
    eqF, memF, setF, eval_conj, eval_ex, eval_iff, eval_disj, eval_neg,
    reference_hom_raw E S, reference_comm E S, eval, put_here,put_elsewhere]

theorem ref_epi (ρ : Val U) (s a b m n : Nat)
    (hs : s < n) (ha : a < n) (hb : b < n) (hm : m < n) :
    eval E S ρ (Epi s a b m n) ↔ AEpi E S (ρ s) (ρ a) (ρ b) (ρ m) := by
  simp (config := { maxSteps := 100000 }) (disch := omega) only [Epi, AEpi, allF, exF, andF, orF, impF, iffF, negF,
    eqF, memF, setF, eval_conj, eval_ex, eval_iff, eval_disj, eval_neg,
    reference_hom_raw E S, reference_comm E S, eval, put_here,put_elsewhere]

theorem ref_truthpullback (ρ : Val U) (s t omega truth a b m chi n : Nat)
    (hs : s < n) (ht : t < n) (homega : omega < n) (htruth : truth < n) (ha : a < n) (hb : b < n) (hm : m < n) (hchi : chi < n) :
    eval E S ρ (TruthPullback s t omega truth a b m chi n) ↔ ATruthPullback E S (ρ s) (ρ t) (ρ omega) (ρ truth) (ρ a) (ρ b) (ρ m) (ρ chi) := by
  simp (config := { maxSteps := 100000 }) (disch := omega) only [TruthPullback, ATruthPullback, allF, exF, andF, orF, impF, iffF, negF,
    eqF, memF, setF, eval_conj, eval_ex, eval_iff, eval_disj, eval_neg,
    reference_hom_raw E S, reference_comm E S, reference_comp E S, eval, put_here,put_elsewhere]

theorem ref_classifier (ρ : Val U) (s t n : Nat)
    (hs : s < n) (ht : t < n) :
    eval E S ρ (Classifier s t n) ↔ AClassifier E S (ρ s) (ρ t) := by
  simp (config := { maxSteps := 100000 }) (disch := omega) only [Classifier, AClassifier, allF, exF, andF, orF, impF, iffF, negF,
    eqF, memF, setF, eval_conj, eval_ex, eval_iff, eval_disj, eval_neg,
    reference_hom_raw E S, ref_mono E S, ref_truthpullback E S, eval, put_here,put_elsewhere]

theorem ref_generator (ρ : Val U) (s t n : Nat)
    (hs : s < n) (ht : t < n) :
    eval E S ρ (Generator s t n) ↔ AGenerator E S (ρ s) (ρ t) := by
  simp (config := { maxSteps := 100000 }) (disch := omega) only [Generator, AGenerator, allF, exF, andF, orF, impF, iffF, negF,
    eqF, memF, setF, eval_conj, eval_ex, eval_iff, eval_disj, eval_neg,
    reference_hom_raw E S, reference_comm E S, eval, put_here,put_elsewhere]

theorem ref_nno (ρ : Val U) (s t n : Nat)
    (hs : s < n) (ht : t < n) :
    eval E S ρ (NNO s t n) ↔ ANNO E S (ρ s) (ρ t) := by
  simp (config := { maxSteps := 100000 }) (disch := omega) only [NNO, ANNO, allF, exF, andF, orF, impF, iffF, negF,
    eqF, memF, setF, eval_conj, eval_ex, eval_iff, eval_disj, eval_neg,
    reference_hom_raw E S, reference_comp E S, reference_comm E S, eval, put_here,put_elsewhere]

theorem ref_splitepis (ρ : Val U) (s n : Nat)
    (hs : s < n) :
    eval E S ρ (SplitEpis s n) ↔ ASplitEpis E S (ρ s) := by
  simp (config := { maxSteps := 100000 }) (disch := omega) only [SplitEpis, ASplitEpis, allF, exF, andF, orF, impF, iffF, negF,
    eqF, memF, setF, eval_conj, eval_ex, eval_iff, eval_disj, eval_neg,
    ref_epi E S, reference_hom_raw E S, CompEdge, reference_edge E S, AEdge, eval, put_here,put_elsewhere]

theorem ref_etcs (ρ : Val U) (s n : Nat)
    (hs : s < n) :
    eval E S ρ (ETCS s n) ↔ AETCS E S (ρ s) := by
  simp (config := { maxSteps := 100000 }) (disch := omega) only [ETCS, AETCS, allF, exF, andF, orF, impF, iffF, negF,
    eqF, memF, setF, eval_conj, eval_ex, eval_iff, eval_disj, eval_neg,
    ref_graphcategory E S, ref_initial E S, ref_terminal E S, ref_products E S, ref_equalizers E S, ref_exponentials E S, ref_classifier E S, ref_generator E S, reference_hom_raw E S, ref_nno E S, ref_splitepis E S, eval, put_here,put_elsewhere]

def AEndo (i s sall : U) : Prop :=
  S i ∧
  (∀ u : U, E u i ↔ ∃ x : U, Unordered E S x x u) ∧
  MapGraph E S i sall s ∧
  (∀ x y z : U, AEdge E S s x z ∧ AEdge E S s y z → x = y) ∧
  (∀ a c : U, S a →
    (∃ u : U, Unordered E S a a u ∧ AEdge E S s u c) →
    ∀ y : U, E y c ↔ ∃ x : U,
      E x a ∧ ∃ u : U, Unordered E S x x u ∧ AEdge E S s u y)

theorem reference_endo (ρ : Val U) (i s sall n : Nat)
    (hi : i < n) (hs : s < n) (ha : sall < n) :
    eval E S ρ (Endo i s sall n) ↔ AEndo E S (ρ i) (ρ s) (ρ sall) := by
  simp (disch := omega) only [Endo,AEndo,AEdge,Injective,allF,exF,andF,impF,iffF,eqF,memF,setF,
    eval_ex,eval_conj,eval_iff,reference_single E S,reference_mapOn E S,reference_edge E S,
    eval,put_here,put_elsewhere]
  constructor
  · rintro ⟨hI,hSingle,hMap,hInj,hDirect⟩
    exact ⟨hI,hSingle,hMap,hInj,fun a c ha => hDirect a ha c⟩
  · rintro ⟨hI,hSingle,hMap,hInj,hDirect⟩
    exact ⟨hI,hSingle,hMap,hInj,fun a ha c => hDirect a c ha⟩

def ALargeSets (s o sall v : U) : Prop :=
  (S o ∧ ∀ a : U, E a o ↔ AObj E S s a) ∧
  (S sall ∧ ∀ x : U, E x sall ↔ S x) ∧
  (S v ∧ ∀ x : U, E x v) ∧
  AObj E S s o ∧ E o o ∧ AObj E S s sall ∧ E sall o ∧
  (∀ a : U, S a ∧ (∀ x : U, E x a → S x) → AObj E S s a) ∧
  (∀ a x : U, Unordered E S x x a → AObj E S s a) ∧
  (∀ a b : U, AObj E S s a ∧ S b ∧ (∀ x : U, E x b → E x a) → AObj E S s b) ∧
  ¬ AObj E S s v ∧ ∀ x : U, E x v ↔ ∃ a : U, E a o ∧ E x a

theorem reference_large (ρ : Val U) (s o sall v n : Nat)
    (hs : s < n) (ho : o < n) (ha : sall < n) (hv : v < n) :
    eval E S ρ (LargeSets s o sall v n) ↔ ALargeSets E S (ρ s) (ρ o) (ρ sall) (ρ v) := by
  simp (disch := omega) only [LargeSets,ALargeSets,AllObjects,AllSets,Universal,ReferenceTargetSyntax.Sub,
    allF,exF,andF,impF,iffF,negF,memF,setF,eval_conj,eval_ex,eval_iff,eval_neg,
    reference_obj_raw E S,reference_single E S,eval,put_here,put_elsewhere]


def ARec (s x y : U) : Prop :=
  ∃ w z, Unordered E S y y w ∧ AEdge E S s w z ∧ E x z

theorem reference_rec_raw (ρ : Val U) (s x y n : Nat)
    (hs : s < n) (hx : x < n) (hy : y < n) :
    eval E S ρ (RecMem s x y n) ↔ ARec E S (ρ s) (ρ x) (ρ y) := by
  simp (disch := omega) only [RecMem,ARec,exF,andF,memF,eval_ex,eval_conj,eval,
    reference_single E S,reference_edge E S,put_here,put_elsewhere]

def ARUPair (s a b p : U) : Prop := ∀ x : U, ARec E S s x p ↔ x = a ∨ x = b
def ARPair (s a b p : U) : Prop := ∃ x y : U,
  ARUPair E S s a a x ∧ ARUPair E S s a b y ∧ ARUPair E S s x y p
def AREdge (s g a b : U) : Prop := ∃ p : U, ARPair E S s a b p ∧ ARec E S s p g
def ARSub (s a b : U) : Prop := ∀ x : U, ARec E S s x a → ARec E S s x b
def ARMap (s a b g : U) : Prop :=
  (∀ p : U, ARec E S s p g → ∃ x y : U, ARec E S s x a ∧ ARec E S s y b ∧ ARPair E S s x y p) ∧
  ∀ x : U, ARec E S s x a → ∃ y : U, ARec E S s y b ∧ AREdge E S s g x y ∧
    ∀ z : U, AREdge E S s g x z → z = y

def ARFiniteOps (s : U) : Prop :=
  (∃ e : U, ∀ x : U, ¬ ARec E S s x e) ∧
  (∀ a b : U, ∃ p : U, ARUPair E S s a b p) ∧
  (∀ a : U, ∃ u : U, ∀ x : U, ARec E S s x u ↔ ∃ b : U, ARec E S s b a ∧ ARec E S s x b) ∧
  (∀ a : U, ∃ p : U, ∀ x : U, ARec E S s x p ↔ ARSub E S s x a) ∧
  (∀ a b : U, ∃ p : U, ∀ z : U, ARec E S s z p ↔ ∃ x y : U,
    ARec E S s x a ∧ ARec E S s y b ∧ ARPair E S s x y z) ∧
  (∀ a b : U, ∃ e : U, ∀ g : U, ARec E S s g e ↔ ARMap E S s a b g)

theorem ref_rupair (ρ : Val U) (s a b p n : Nat)
    (hs : s < n) (ha : a < n) (hb : b < n) (hp : p < n) :
    eval E S ρ (RUPair s a b p n) ↔ ARUPair E S (ρ s) (ρ a) (ρ b) (ρ p) := by
  simp (disch := omega) only [RUPair, ARUPair, allF, exF, andF, orF, impF, iffF, negF,
    eqF, eval_ex, eval_conj, eval_iff, eval_disj, eval_neg, reference_rec_raw E S, eval, put_here,put_elsewhere]

theorem ref_rpair (ρ : Val U) (s a b p n : Nat)
    (hs : s < n) (ha : a < n) (hb : b < n) (hp : p < n) :
    eval E S ρ (RPair s a b p n) ↔ ARPair E S (ρ s) (ρ a) (ρ b) (ρ p) := by
  simp (disch := omega) only [RPair, ARPair, allF, exF, andF, orF, impF, iffF, negF,
    eqF, eval_ex, eval_conj, eval_iff, eval_disj, eval_neg, ref_rupair E S, eval, put_here,put_elsewhere]

theorem ref_redge (ρ : Val U) (s g a b n : Nat)
    (hs : s < n) (hg : g < n) (ha : a < n) (hb : b < n) :
    eval E S ρ (REdge s g a b n) ↔ AREdge E S (ρ s) (ρ g) (ρ a) (ρ b) := by
  simp (disch := omega) only [REdge, AREdge, allF, exF, andF, orF, impF, iffF, negF,
    eqF, eval_ex, eval_conj, eval_iff, eval_disj, eval_neg, ref_rpair E S, reference_rec_raw E S, eval, put_here,put_elsewhere]

theorem ref_rsub (ρ : Val U) (s a b n : Nat)
    (hs : s < n) (ha : a < n) (hb : b < n) :
    eval E S ρ (RSub s a b n) ↔ ARSub E S (ρ s) (ρ a) (ρ b) := by
  simp (disch := omega) only [RSub, ARSub, allF, exF, andF, orF, impF, iffF, negF,
    eqF, eval_ex, eval_conj, eval_iff, eval_disj, eval_neg, reference_rec_raw E S, eval, put_here,put_elsewhere]

theorem ref_rmap (ρ : Val U) (s a b g n : Nat)
    (hs : s < n) (ha : a < n) (hb : b < n) (hg : g < n) :
    eval E S ρ (RMap s a b g n) ↔ ARMap E S (ρ s) (ρ a) (ρ b) (ρ g) := by
  simp (disch := omega) only [RMap, ARMap, allF, exF, andF, orF, impF, iffF, negF,
    eqF, eval_ex, eval_conj, eval_iff, eval_disj, eval_neg, reference_rec_raw E S, ref_rpair E S, ref_redge E S, eval, put_here,put_elsewhere]

theorem ref_rfiniteops (ρ : Val U) (s n : Nat)
    (hs : s < n) :
    eval E S ρ (RFiniteOps s n) ↔ ARFiniteOps E S (ρ s) := by
  simp (disch := omega) only [RFiniteOps, ARFiniteOps, REmpty, RUnion, RPower, RProd, RExp, allF, exF, andF, orF, impF, iffF, negF,
    eqF, eval_ex, eval_conj, eval_iff, eval_disj, eval_neg, reference_rec_raw E S, ref_rupair E S, ref_rsub E S, ref_rpair E S, ref_rmap E S, eval, put_here,put_elsewhere]

theorem functionGraph_reference_iff (s g a b : U) :
    FunctionGraph (ARec E S s) g a b ↔ ARMap E S s a b g := by
  unfold FunctionGraph ARMap AREdge OrderedPair PairSet ARPair ARUPair
  exact and_congr_right (fun _ => forall_congr' (fun x => imp_congr_right (fun _ =>
    exists_congr (fun y => and_assoc))))

theorem finiteOps_reference_iff (s : U) :
    ARFiniteOps E S s ↔ FiniteOperations (ARec E S s) := by
  constructor
  · rintro ⟨empty,pairing,union,power,product,space⟩
    refine ⟨empty,pairing,union,power,product,fun a b => ?_⟩
    obtain ⟨w,hw⟩ := space a b
    exact ⟨w,fun g => (hw g).trans (functionGraph_reference_iff E S s g a b).symm⟩
  · intro h
    refine ⟨h.empty,h.pairing,h.union,h.power,h.product,fun a b => ?_⟩
    obtain ⟨w,hw⟩ := h.functionSpace a b
    exact ⟨w,fun g => (hw g).trans (functionGraph_reference_iff E S s g a b)⟩

theorem reference_finite_operations_adequate (ρ : Val U) (s n : Nat) (fresh : s < n) :
    eval E S ρ (RFiniteOps s n) ↔ FiniteOperations (ARec E S (ρ s)) :=
  (ref_rfiniteops E S ρ s n fresh).trans (finiteOps_reference_iff E S (ρ s))

def ExactRecovery (s e : U) : Prop :=
  S e ∧ ∀ z : U, E z e ↔
    ∃ x y : U, Kuratowski E S x y z ∧ ARec E S s x y

theorem reference_recovery_exact (ρ : Val U) (s e n : Nat)
    (hs : s < n) (he : e < n) :
    eval E S ρ (RecoveryGraph s e n) ↔ ExactRecovery E S (ρ s) (ρ e) := by
  simp (config := { maxSteps := 100000 }) (disch := omega) only
    [RecoveryGraph,ExactRecovery,andF,allF,exF,iffF,setF,memF,eval_ex,eval_conj,
      eval_iff,eval,reference_pair E S,reference_rec_raw E S,put_here,put_elsewhere,
      put_here]

/-- The semantic reference binds one common S. The categorical clauses are
    expressed on actual ambient graph codes by their universal properties. -/
structure ReconstructionReference : Prop where
  witnesses : ∃ i s e objects sets universal : U,
    AEndo E S i s sets ∧ ExactRecovery E S s e ∧ ALargeSets E S s objects sets universal ∧
      AETCS E S s ∧ FiniteOperations (ARec E S s)

theorem reference_reconstruction_adequate (ρ : Val U) :
    eval E S ρ reconstructionWithFiniteOps ↔ ReconstructionReference E S := by
  have core :
      eval E S ρ reconstructionWithFiniteOps ↔
        ∃ i s e objects sets universal : U,
          AEndo E S i s sets ∧ ExactRecovery E S s e ∧ ALargeSets E S s objects sets universal ∧
            AETCS E S s ∧ FiniteOperations (ARec E S s) := by
    simp (config := { maxSteps := 100000 }) (disch := omega) only
      [reconstructionWithFiniteOps,exF,andF,eval_ex,eval_conj,
        reference_endo E S,reference_recovery_exact E S,reference_large E S,ref_etcs E S,
        reference_finite_operations_adequate E S,put_here,put_elsewhere]
  exact core.trans ⟨fun h => ⟨h⟩, ReconstructionReference.witnesses⟩

theorem comprehension_reference_iff (φ : NFUFormula) (ρ : Val U) :
    eval E S ρ (comprehension φ) ↔
      ∀ σ : Val U, (∀ j, j ∉ List.range (nameMax φ + 1) → σ j = ρ j) →
        ∃ a : U, S a ∧
          ∀ x : U, E x a ↔ eval E S (put σ 0 x) φ := by
  -- Prove the unquantified instance first. The witness binder is outside
  -- the complete set of names occurring in the body.
  let a := nameMax φ + 1
  let body := ex a (conj (.set a) (.all 0 (iff (.mem 0 a) φ)))
  have core (σ : Val U) :
      eval E S σ body ↔ ∃ w : U, S w ∧
        ∀ x : U, E x w ↔ eval E S (put σ 0 x) φ := by
    have fresh (w x : U) :
        eval E S (put (put σ a w) 0 x) φ ↔ eval E S (put σ 0 x) φ := by
      apply eval_agree
      intro j hj
      have hn := freeVars_le_nameMax φ j hj
      have hne : j ≠ a := by dsimp [a]; omega
      by_cases hz : j = 0 <;> simp [put,hz,hne]
    have nz : a ≠ 0 := by dsimp [a]; omega
    simp only [body,eval_ex,eval_conj,eval_iff,eval,put_here,
      put_elsewhere _ 0 a _ nz,fresh]
  change eval E S ρ (Protected.closeWith (List.range a) body) ↔ _
  have lemmaEval (l : List Nat) (ν : Val U) :
      eval E S ν (Protected.closeWith l body) ↔
      ∀ σ : Val U, (∀ j, j ∉ l → σ j = ν j) → eval E S σ body := by
    induction l generalizing ν with
    | nil =>
      constructor
      · intro h σ hσ
        have e : σ = ν := funext (fun j => hσ j (by simp))
        exact e.symm ▸ h
      · intro h
        exact h ν (fun _ _ => rfl)
    | cons i l ih =>
      constructor
      · intro h σ hσ
        apply (ih (put ν i (σ i))).1 (h (σ i)) σ
        intro j hj
        by_cases he : j = i
        · subst j; simp [put]
        · rw [put_elsewhere _ _ _ _ he]
          exact hσ j (by simp [he,hj])
      · intro h x
        apply (ih (put ν i x)).2
        intro σ hσ
        apply h σ
        intro j hj
        have he : j ≠ i := by intro eq; subst j; exact hj (by simp)
        exact (hσ j (fun hmem => hj (List.mem_cons_of_mem _ hmem))).trans
          (put_elsewhere _ _ _ _ he)
  exact (lemmaEval _ _).trans
    ⟨fun h σ hs => (core σ).1 (h σ hs),fun h σ hs => (core σ).2 (h σ hs)⟩

theorem reference_choice_iff (ρ : Val U) :
    eval E S ρ choice ↔ HasChoiceSets E S := by
  simp (config := { decide := true }) only
    [choice,HasChoiceSets,allF,exF,andF,impF,setF,memF,eqF,eval_ex,eval_conj,eval,
      put,ite_true,ite_false,and_imp]

theorem reference_extensionality_iff (ρ : Val U) :
    eval E S ρ extensionality ↔ ∀ a b : U, S a → S b →
      (∀ x : U, E x a ↔ E x b) → a = b := by
  simp (config := { decide := true }) only
    [extensionality,allF,exF,andF,impF,iffF,setF,memF,eqF,eval_ex,eval_conj,eval_iff,
      eval,put,ite_true,ite_false,and_imp]


def DedekindInfinity : Prop :=
  ∃ a z g, MapGraph E S a a g ∧ E z a ∧
    (∀ x y w, AEdge E S g x w ∧ AEdge E S g y w → x = y) ∧
    ∀ x, ¬ AEdge E S g x z

theorem reference_infinity_iff (ρ : Val U) : eval E S ρ infinity ↔ DedekindInfinity E S := by
  simp (disch := omega) only [infinity,DedekindInfinity,Injective,allF,exF,andF,impF,negF,
    eqF,memF,eval_ex,eval_conj,eval_neg,eval,reference_mapOn E S,reference_edge E S,
    put_here,put_elsewhere]

structure AmbientReference : Prop where
  membership : ∀ x a, E x a → S a
  extensionality : ∀ a b, S a → S b → (∀ x, E x a ↔ E x b) → a = b
  infinity : DedekindInfinity E S
  choice : HasChoiceSets E S
  comprehension : ∀ φ, (∃ τ, LexStrat τ φ) → ∀ ρ : Val U,
    ∃ a, S a ∧ ∀ x, E x a ↔ eval E S (put ρ 0 x) φ

theorem target_v1_semantic_adequacy (point : U) :
    Models E S TargetV1Candidate ↔ AmbientReference E S ∧ ReconstructionReference E S := by
  let ρ₀ : Val U := fun _ => point
  constructor
  · intro h
    refine ⟨⟨h _ .sethood ρ₀,(reference_extensionality_iff E S ρ₀).1 (h _ .ext ρ₀),
      (reference_infinity_iff E S ρ₀).1 (h _ .infinity ρ₀),
      (reference_choice_iff E S ρ₀).1 (h _ .choice ρ₀),?_⟩,
      (reference_reconstruction_adequate E S ρ₀).1 (h _ .reconstruction ρ₀)⟩
    intro φ hs ρ
    exact (comprehension_reference_iff E S φ ρ).1 (h _ (.comprehension φ hs) ρ) ρ
      (fun _ _ => rfl)
  · rintro ⟨h,hrec⟩ p hp ρ
    cases hp with
    | ext => exact (reference_extensionality_iff E S ρ).2 h.extensionality
    | sethood => exact h.membership
    | infinity => exact (reference_infinity_iff E S ρ).2 h.infinity
    | choice => exact (reference_choice_iff E S ρ).2 h.choice
    | comprehension φ hs =>
      exact (comprehension_reference_iff E S φ ρ).2 (fun σ _ => h.comprehension φ hs σ)
    | reconstruction => exact (reference_reconstruction_adequate E S ρ).2 hrec

end Holmes.ArbitraryReference

namespace Holmes.ArbitraryReference

open ReferenceTargetSyntax Syntactic
open ModelTheory.ZCSourceSyntax.Relational

/-- The closed first-order theory of the independently stated semantic
    clauses. The definition refers only to those clauses and truth. -/
def ReferenceTheory (p : NFUFormula) : Prop :=
  Closed p ∧ ∀ (U : Type) (E : U → U → Prop) (S : U → Prop),
    AmbientReference E S → ReconstructionReference E S → ∀ ρ, eval E S ρ p

theorem candidate_in_reference (p : NFUFormula) (h : TargetV1Candidate p) :
    ReferenceTheory p := by
  refine ⟨target_v1_sentences h,?_⟩
  intro U E S ha hr ρ
  exact (target_v1_semantic_adequacy E S (ρ 0)).2 ⟨ha,hr⟩ p h ρ

theorem reference_axiom_derivable (p : NFUFormula) (h : ReferenceTheory p) :
    Derives TargetV1Candidate p := by
  apply Classical.byContradiction
  intro missing
  have hc : Con (Extend TargetV1Candidate (neg p)) := by
    intro contradiction
    exact missing (.mp (.classical p) (deduction_closed (closed_neg h.1) contradiction))
  obtain ⟨U,point,E,S,model⟩ := Protected.complete hc
  have base : Models E S TargetV1Candidate := fun q hq => model q (Or.inl hq)
  obtain ⟨ha,hr⟩ := (target_v1_semantic_adequacy E S point).1 base
  exact model (neg p) (Or.inr rfl) (fun _ => point) (h.2 U E S ha hr (fun _ => point))

theorem reference_derives_iff (p : NFUFormula) :
    Derives ReferenceTheory p ↔ Derives TargetV1Candidate p :=
  ⟨Protected.bind_axioms reference_axiom_derivable, derives_mono candidate_in_reference⟩

/-- The same comparison applies to models in every Lean universe.
    Completeness only needs to produce small countermodels. -/
theorem reference_models_iff {U : Type u} (E : U → U → Prop) (S : U → Prop) :
    Models E S ReferenceTheory ↔ Models E S TargetV1Candidate :=
  ⟨fun h p hp => h p (candidate_in_reference p hp),
    fun h p hp => soundness E S h (reference_axiom_derivable p hp)⟩

theorem reference_consistency_iff : Con ReferenceTheory ↔ Con TargetV1Candidate :=
  not_congr (reference_derives_iff .bot)

end Holmes.ArbitraryReference
