import Holmes.ReferenceRelations

/-! Read back the category part of the candidate syntax as predicates on
actual ambient object and arrow codes. These definitions mirror the
independent first-order formulas; no category axiom is assumed here. -/
namespace Holmes.RankData
set_option maxHeartbeats 4000000
open Holmes.ReferenceTargetSyntax
open Holmes.ModelTheory.ZCSourceSyntax.Relational
universe u
variable {U : Type u} (D : RankData U)

def AGraphCategory (s : D.A) : Prop :=
  (∀ a, D.AObj s a → ∃ f, D.AHom s a a f ∧ D.AId a f ∧
    ∀ g, D.AHom s a a g ∧ D.AId a g → g = f) ∧
  (∀ a b c f g, D.AHom s a b f ∧ D.AHom s b c g →
    ∃ h, D.AHom s a c h ∧ D.AComp f g h ∧
      ∀ k, D.AHom s a c k ∧ D.AComp f g k → k = h)

def AInitial (s z : D.A) : Prop := D.AObj s z ∧ ∀ a, D.AObj s a →
  ∃ f, D.AHom s z a f ∧ ∀ g, D.AHom s z a g → g = f

def ATerminal (s t : D.A) : Prop := D.AObj s t ∧ ∀ a, D.AObj s a →
  ∃ f, D.AHom s a t f ∧ ∀ g, D.AHom s a t g → g = f

def AProduct (s a b p l r : D.A) : Prop :=
  D.AHom s p a l ∧ D.AHom s p b r ∧
    ∀ c f g, D.AHom s c a f ∧ D.AHom s c b g →
      ∃ h, D.AHom s c p h ∧ D.AComp h l f ∧ D.AComp h r g ∧
        ∀ k, D.AHom s c p k ∧ D.AComp k l f ∧ D.AComp k r g → k = h

def AProducts (s : D.A) : Prop := ∀ a b, D.AObj s a ∧ D.AObj s b →
  ∃ p l r, D.AProduct s a b p l r

def AEqualizer (s a b f g e i : D.A) : Prop := D.AHom s e a i ∧ D.AComm i f i g ∧
  ∀ c h, D.AHom s c a h ∧ D.AComm h f h g →
    ∃ k, D.AHom s c e k ∧ D.AComp k i h ∧
      ∀ l, D.AHom s c e l ∧ D.AComp l i h → l = k

def AEqualizers (s : D.A) : Prop := ∀ a b f g, D.AHom s a b f ∧ D.AHom s a b g →
  ∃ e i, D.AEqualizer s a b f g e i

def ATranspose (s a b e p l r ev c q lc rc f g : D.A) : Prop :=
  D.AHom s c e g ∧ ∃ u, D.AHom s q p u ∧ D.AComm u l lc g ∧ D.AComp u r rc ∧ D.AComp u ev f

def AExponential (s a b e p l r ev : D.A) : Prop := D.AProduct s e a p l r ∧ D.AHom s p b ev ∧
  ∀ c q lc rc f, D.AProduct s c a q lc rc ∧ D.AHom s q b f →
    ∃ g, D.ATranspose s a b e p l r ev c q lc rc f g ∧
      ∀ k, D.ATranspose s a b e p l r ev c q lc rc f k → k = g

def AExponentials (s : D.A) : Prop := ∀ a b, D.AObj s a ∧ D.AObj s b →
  ∃ e p l r ev, D.AExponential s a b e p l r ev

def AMono (s a b m : D.A) : Prop := D.AHom s a b m ∧
  ∀ c f g, D.AHom s c a f ∧ D.AHom s c a g ∧ D.AComm f m g m → f = g

def AEpi (s a b m : D.A) : Prop := D.AHom s a b m ∧
  ∀ c f g, D.AHom s b c f ∧ D.AHom s b c g ∧ D.AComm m f m g → f = g

def ATruthPullback (s t omega truth a b m chi : D.A) : Prop := D.AHom s b omega chi ∧
  (∀ leg, D.AHom s a t leg → D.AComm m chi leg truth) ∧
  (∀ c h leg, D.AHom s c b h ∧ D.AHom s c t leg ∧ D.AComm h chi leg truth →
    ∃ u, D.AHom s c a u ∧ D.AComp u m h ∧
      ∀ v, D.AHom s c a v ∧ D.AComp v m h → v = u)

def AClassifier (s t : D.A) : Prop := ∃ omega truth, D.AHom s t omega truth ∧
  ∀ a b m, D.AMono s a b m → ∃ chi, D.ATruthPullback s t omega truth a b m chi ∧
    ∀ psi, D.ATruthPullback s t omega truth a b m psi → psi = chi

def AGenerator (s t : D.A) : Prop := ∀ a b f g, D.AHom s a b f ∧ D.AHom s a b g ∧
  (∀ p, D.AHom s t a p → D.AComm p f p g) → f = g

def ANNO (s t : D.A) : Prop := ∃ n z succ, D.AHom s t n z ∧ D.AHom s n n succ ∧
  ∀ a p f, D.AHom s t a p ∧ D.AHom s a a f →
    ∃ g, D.AHom s n a g ∧ D.AComp z g p ∧ D.AComm succ g g f ∧
      ∀ h, D.AHom s n a h ∧ D.AComp z h p ∧ D.AComm succ h h f → h = g

def ASplitEpis (s : D.A) : Prop := ∀ a b f, D.AEpi s a b f →
  ∃ g, D.AHom s b a g ∧ ∀ x y : D.A,
    (∃ w : D.A, D.AEdge g x w ∧ D.AEdge f w y) ↔ D.Bmem x.val b.val ∧ x = y

def AETCS (s : D.A) : Prop := D.AGraphCategory s ∧ ∃ z t,
  D.AInitial s z ∧ D.ATerminal s t ∧ D.AProducts s ∧ D.AEqualizers s ∧ D.AExponentials s ∧
  D.AClassifier s t ∧ D.AGenerator s t ∧ (¬ ∃ f, D.AHom s t z f) ∧ D.ANNO s t ∧ D.ASplitEpis s

/-! Local rewrite proofs. Each call preserves the fresh-index discipline.
Keep the graph and object equivalences opaque; they have been proved at the
atomic level in ReferenceRelations and ReferenceGraphAdequacy. -/

theorem ref_graphcategory (ρ : Val D.A) (s n : Nat)
    (hs : s < n) :
    D.RefEval ρ (GraphCategory s n) ↔ D.AGraphCategory (ρ s) := by
  simp (config := { maxSteps := 100000 }) (disch := omega) only [GraphCategory, AGraphCategory, allF, exF, andF, orF, impF, iffF, negF,
    eqF, memF, setF, eval_conj, eval_ex, eval_iff, eval_disj, eval_neg,
    D.reference_obj_raw, D.reference_hom_raw, D.reference_id, D.reference_comp, eval, put_here,put_elsewhere]

theorem ref_initial (ρ : Val D.A) (s z n : Nat)
    (hs : s < n) (hz : z < n) :
    D.RefEval ρ (Initial s z n) ↔ D.AInitial (ρ s) (ρ z) := by
  simp (config := { maxSteps := 100000 }) (disch := omega) only [Initial, AInitial, allF, exF, andF, orF, impF, iffF, negF,
    eqF, memF, setF, eval_conj, eval_ex, eval_iff, eval_disj, eval_neg,
    D.reference_obj_raw, D.reference_hom_raw, eval, put_here,put_elsewhere]

theorem ref_terminal (ρ : Val D.A) (s t n : Nat)
    (hs : s < n) (ht : t < n) :
    D.RefEval ρ (Terminal s t n) ↔ D.ATerminal (ρ s) (ρ t) := by
  simp (config := { maxSteps := 100000 }) (disch := omega) only [Terminal, ATerminal, allF, exF, andF, orF, impF, iffF, negF,
    eqF, memF, setF, eval_conj, eval_ex, eval_iff, eval_disj, eval_neg,
    D.reference_obj_raw, D.reference_hom_raw, eval, put_here,put_elsewhere]

theorem ref_product (ρ : Val D.A) (s a b p l r n : Nat)
    (hs : s < n) (ha : a < n) (hb : b < n) (hp : p < n) (hl : l < n) (hr : r < n) :
    D.RefEval ρ (Product s a b p l r n) ↔ D.AProduct (ρ s) (ρ a) (ρ b) (ρ p) (ρ l) (ρ r) := by
  simp (config := { maxSteps := 100000 }) (disch := omega) only [Product, AProduct, allF, exF, andF, orF, impF, iffF, negF,
    eqF, memF, setF, eval_conj, eval_ex, eval_iff, eval_disj, eval_neg,
    D.reference_hom_raw, D.reference_comp, eval, put_here,put_elsewhere]

theorem ref_products (ρ : Val D.A) (s n : Nat)
    (hs : s < n) :
    D.RefEval ρ (Products s n) ↔ D.AProducts (ρ s) := by
  simp (config := { maxSteps := 100000 }) (disch := omega) only [Products, AProducts, allF, exF, andF, orF, impF, iffF, negF,
    eqF, memF, setF, eval_conj, eval_ex, eval_iff, eval_disj, eval_neg,
    D.reference_obj_raw, D.ref_product, eval, put_here,put_elsewhere]

theorem ref_equalizer (ρ : Val D.A) (s a b f g e i n : Nat)
    (hs : s < n) (ha : a < n) (hb : b < n) (hf : f < n) (hg : g < n) (he : e < n) (hi : i < n) :
    D.RefEval ρ (Equalizer s a b f g e i n) ↔ D.AEqualizer (ρ s) (ρ a) (ρ b) (ρ f) (ρ g) (ρ e) (ρ i) := by
  simp (config := { maxSteps := 100000 }) (disch := omega) only [Equalizer, AEqualizer, allF, exF, andF, orF, impF, iffF, negF,
    eqF, memF, setF, eval_conj, eval_ex, eval_iff, eval_disj, eval_neg,
    D.reference_hom_raw, D.reference_comm, D.reference_comp, eval, put_here,put_elsewhere]

theorem ref_equalizers (ρ : Val D.A) (s n : Nat)
    (hs : s < n) :
    D.RefEval ρ (Equalizers s n) ↔ D.AEqualizers (ρ s) := by
  simp (config := { maxSteps := 100000 }) (disch := omega) only [Equalizers, AEqualizers, allF, exF, andF, orF, impF, iffF, negF,
    eqF, memF, setF, eval_conj, eval_ex, eval_iff, eval_disj, eval_neg,
    D.reference_hom_raw, D.ref_equalizer, eval, put_here,put_elsewhere]

theorem ref_transpose (ρ : Val D.A) (s a b e p l r ev c q lc rc f g n : Nat)
    (hs : s < n) (ha : a < n) (hb : b < n) (he : e < n) (hp : p < n) (hl : l < n) (hr : r < n) (hev : ev < n) (hc : c < n) (hq : q < n) (hlc : lc < n) (hrc : rc < n) (hf : f < n) (hg : g < n) :
    D.RefEval ρ (Transpose s a b e p l r ev c q lc rc f g n) ↔ D.ATranspose (ρ s) (ρ a) (ρ b) (ρ e) (ρ p) (ρ l) (ρ r) (ρ ev) (ρ c) (ρ q) (ρ lc) (ρ rc) (ρ f) (ρ g) := by
  simp (config := { maxSteps := 100000 }) (disch := omega) only [Transpose, ATranspose, allF, exF, andF, orF, impF, iffF, negF,
    eqF, memF, setF, eval_conj, eval_ex, eval_iff, eval_disj, eval_neg,
    D.reference_hom_raw, D.reference_comm, D.reference_comp, eval, put_here,put_elsewhere]

theorem ref_exponential (ρ : Val D.A) (s a b e p l r ev n : Nat)
    (hs : s < n) (ha : a < n) (hb : b < n) (he : e < n) (hp : p < n) (hl : l < n) (hr : r < n) (hev : ev < n) :
    D.RefEval ρ (Exponential s a b e p l r ev n) ↔ D.AExponential (ρ s) (ρ a) (ρ b) (ρ e) (ρ p) (ρ l) (ρ r) (ρ ev) := by
  simp (config := { maxSteps := 100000 }) (disch := omega) only [Exponential, AExponential, allF, exF, andF, orF, impF, iffF, negF,
    eqF, memF, setF, eval_conj, eval_ex, eval_iff, eval_disj, eval_neg,
    D.ref_product, D.reference_hom_raw, D.ref_transpose, eval, put_here,put_elsewhere]

theorem ref_exponentials (ρ : Val D.A) (s n : Nat)
    (hs : s < n) :
    D.RefEval ρ (Exponentials s n) ↔ D.AExponentials (ρ s) := by
  simp (config := { maxSteps := 100000 }) (disch := omega) only [Exponentials, AExponentials, allF, exF, andF, orF, impF, iffF, negF,
    eqF, memF, setF, eval_conj, eval_ex, eval_iff, eval_disj, eval_neg,
    D.reference_obj_raw, D.ref_exponential, eval, put_here,put_elsewhere]

theorem ref_mono (ρ : Val D.A) (s a b m n : Nat)
    (hs : s < n) (ha : a < n) (hb : b < n) (hm : m < n) :
    D.RefEval ρ (Mono s a b m n) ↔ D.AMono (ρ s) (ρ a) (ρ b) (ρ m) := by
  simp (config := { maxSteps := 100000 }) (disch := omega) only [Mono, AMono, allF, exF, andF, orF, impF, iffF, negF,
    eqF, memF, setF, eval_conj, eval_ex, eval_iff, eval_disj, eval_neg,
    D.reference_hom_raw, D.reference_comm, eval, put_here,put_elsewhere]

theorem ref_epi (ρ : Val D.A) (s a b m n : Nat)
    (hs : s < n) (ha : a < n) (hb : b < n) (hm : m < n) :
    D.RefEval ρ (Epi s a b m n) ↔ D.AEpi (ρ s) (ρ a) (ρ b) (ρ m) := by
  simp (config := { maxSteps := 100000 }) (disch := omega) only [Epi, AEpi, allF, exF, andF, orF, impF, iffF, negF,
    eqF, memF, setF, eval_conj, eval_ex, eval_iff, eval_disj, eval_neg,
    D.reference_hom_raw, D.reference_comm, eval, put_here,put_elsewhere]

theorem ref_truthpullback (ρ : Val D.A) (s t omega truth a b m chi n : Nat)
    (hs : s < n) (ht : t < n) (homega : omega < n) (htruth : truth < n) (ha : a < n) (hb : b < n) (hm : m < n) (hchi : chi < n) :
    D.RefEval ρ (TruthPullback s t omega truth a b m chi n) ↔ D.ATruthPullback (ρ s) (ρ t) (ρ omega) (ρ truth) (ρ a) (ρ b) (ρ m) (ρ chi) := by
  simp (config := { maxSteps := 100000 }) (disch := omega) only [TruthPullback, ATruthPullback, allF, exF, andF, orF, impF, iffF, negF,
    eqF, memF, setF, eval_conj, eval_ex, eval_iff, eval_disj, eval_neg,
    D.reference_hom_raw, D.reference_comm, D.reference_comp, eval, put_here,put_elsewhere]

theorem ref_classifier (ρ : Val D.A) (s t n : Nat)
    (hs : s < n) (ht : t < n) :
    D.RefEval ρ (Classifier s t n) ↔ D.AClassifier (ρ s) (ρ t) := by
  simp (config := { maxSteps := 100000 }) (disch := omega) only [Classifier, AClassifier, allF, exF, andF, orF, impF, iffF, negF,
    eqF, memF, setF, eval_conj, eval_ex, eval_iff, eval_disj, eval_neg,
    D.reference_hom_raw, D.ref_mono, D.ref_truthpullback, eval, put_here,put_elsewhere]

theorem ref_generator (ρ : Val D.A) (s t n : Nat)
    (hs : s < n) (ht : t < n) :
    D.RefEval ρ (Generator s t n) ↔ D.AGenerator (ρ s) (ρ t) := by
  simp (config := { maxSteps := 100000 }) (disch := omega) only [Generator, AGenerator, allF, exF, andF, orF, impF, iffF, negF,
    eqF, memF, setF, eval_conj, eval_ex, eval_iff, eval_disj, eval_neg,
    D.reference_hom_raw, D.reference_comm, eval, put_here,put_elsewhere]

theorem ref_nno (ρ : Val D.A) (s t n : Nat)
    (hs : s < n) (ht : t < n) :
    D.RefEval ρ (NNO s t n) ↔ D.ANNO (ρ s) (ρ t) := by
  simp (config := { maxSteps := 100000 }) (disch := omega) only [NNO, ANNO, allF, exF, andF, orF, impF, iffF, negF,
    eqF, memF, setF, eval_conj, eval_ex, eval_iff, eval_disj, eval_neg,
    D.reference_hom_raw, D.reference_comp, D.reference_comm, eval, put_here,put_elsewhere]

theorem ref_splitepis (ρ : Val D.A) (s n : Nat)
    (hs : s < n) :
    D.RefEval ρ (SplitEpis s n) ↔ D.ASplitEpis (ρ s) := by
  simp (config := { maxSteps := 100000 }) (disch := omega) only [SplitEpis, ASplitEpis, allF, exF, andF, orF, impF, iffF, negF,
    eqF, memF, setF, eval_conj, eval_ex, eval_iff, eval_disj, eval_neg,
    D.ref_epi, D.reference_hom_raw, CompEdge, D.reference_edge, AEdge, ambientMember, eval, put_here,put_elsewhere]

theorem ref_etcs (ρ : Val D.A) (s n : Nat)
    (hs : s < n) :
    D.RefEval ρ (ETCS s n) ↔ D.AETCS (ρ s) := by
  simp (config := { maxSteps := 100000 }) (disch := omega) only [ETCS, AETCS, allF, exF, andF, orF, impF, iffF, negF,
    eqF, memF, setF, eval_conj, eval_ex, eval_iff, eval_disj, eval_neg,
    D.ref_graphcategory, D.ref_initial, D.ref_terminal, D.ref_products, D.ref_equalizers, D.ref_exponentials, D.ref_classifier, D.ref_generator, D.reference_hom_raw, D.ref_nno, D.ref_splitepis, eval, put_here,put_elsewhere]

end Holmes.RankData
