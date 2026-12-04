import NFUTopos.ZFCOmegaInduction

namespace NFUTopos
namespace ZFFiniteRecursion
universe u
variable {W : Type u} {m : W → W → Prop}
open ZFNatural ZFOrdinal ZFFormula

/-- Internal unordered pairing, with all quantifiers ranging over the source
    model, not over external subsets. -/
def IsPair (m : W → W → Prop) (a b p : W) : Prop :=
  ∀ z, m z p ↔ z = a ∨ z = b

noncomputable def upair (h : ZFCAxioms m) (a b : W) : W :=
  Classical.choose (h.pairing a b)

theorem upair_spec (h : ZFCAxioms m) (a b : W) : IsPair m a b (upair h a b) :=
  Classical.choose_spec (h.pairing a b)

theorem upair_unique (h : ZFCAxioms m) {a b p q : W}
    (hp : IsPair m a b p) (hq : IsPair m a b q) : p = q :=
  h.extensionality p q (fun x => (hp x).trans (hq x).symm)

/-- Kuratowski pair, interpreted in an arbitrary model of ZFC. -/
noncomputable def opair (h : ZFCAxioms m) (a b : W) : W :=
  upair h (upair h a a) (upair h a b)

def IsOPair (m : W → W → Prop) (a b p : W) : Prop :=
  ∃ s t, IsPair m a a s ∧ IsPair m a b t ∧ IsPair m s t p

theorem opair_spec (h : ZFCAxioms m) (a b : W) : IsOPair m a b (opair h a b) :=
  ⟨_,_,upair_spec h a a,upair_spec h a b,upair_spec h _ _⟩

theorem opair_unique (h : ZFCAxioms m) {a b p : W} (hp : IsOPair m a b p) :
    p = opair h a b := by
  obtain ⟨s,t,hs,ht,hp⟩ := hp
  have es := upair_unique h hs (upair_spec h a a)
  have et := upair_unique h ht (upair_spec h a b)
  subst s; subst t
  exact upair_unique h hp (upair_spec h _ _)

theorem upair_mem (h : ZFCAxioms m) (a b : W) : m a (upair h a b) :=
  (upair_spec h a b a).mpr (Or.inl rfl)

theorem upair_mem_right (h : ZFCAxioms m) (a b : W) : m b (upair h a b) :=
  (upair_spec h a b b).mpr (Or.inr rfl)

theorem singleton_eq (h : ZFCAxioms m) {a b : W}
    (he : upair h a a = upair h b b) : a = b := by
  have hm := upair_mem h a a
  rw [he] at hm
  rcases (upair_spec h b b a).mp hm with e | e <;> exact e

theorem singleton_eq_pair (h : ZFCAxioms m) {a b c : W}
    (he : upair h a a = upair h b c) : b = a ∧ c = a := by
  have hb := upair_mem h b c
  have hc := upair_mem_right h b c
  rw [← he] at hb hc
  exact ⟨((upair_spec h a a b).mp hb).elim id id,
    ((upair_spec h a a c).mp hc).elim id id⟩

theorem pair_right_cancel (h : ZFCAxioms m) {a b c : W}
    (he : upair h a b = upair h a c) : b = c := by
  have hb := upair_mem_right h a b
  have hc := upair_mem_right h a c
  rw [he] at hb
  rw [← he] at hc
  rcases (upair_spec h a c b).mp hb with e | e
  · rcases (upair_spec h a b c).mp hc with f | f
    · exact e.trans f.symm
    · exact f.symm
  · exact e

theorem opair_inj (h : ZFCAxioms m) {a b c d : W}
    (he : opair h a b = opair h c d) : a = c ∧ b = d := by
  have hs := upair_mem h (upair h a a) (upair h a b)
  change m (upair h a a) (opair h a b) at hs
  rw [he] at hs
  have eac : a = c := by
    rcases (upair_spec h (upair h c c) (upair h c d) _).mp hs with e | e
    · exact singleton_eq h e
    · exact (singleton_eq_pair h e).1.symm
  subst c
  have ht := upair_mem_right h (upair h a a) (upair h a b)
  change m (upair h a b) (opair h a b) at ht
  rw [he] at ht
  rcases (upair_spec h (upair h a a) (upair h a d) _).mp ht with e | e
  · have eba := (singleton_eq_pair h e.symm).2
    subst b
    have hd := upair_mem_right h (upair h a a) (upair h a d)
    change m (upair h a d) (opair h a d) at hd
    rw [← he] at hd
    rcases (upair_spec h (upair h a a) (upair h a a) _).mp hd with f | f
    · exact ⟨rfl,(singleton_eq_pair h f.symm).2.symm⟩
    · exact ⟨rfl,(singleton_eq_pair h f.symm).2.symm⟩
  · exact ⟨rfl,pair_right_cancel h e⟩

/-- The internal set g ∪ {p}. -/
theorem insert_exists (h : ZFCAxioms m) (g p : W) :
    ∃ q, ∀ x, m x q ↔ m x g ∨ x = p := by
  obtain ⟨q,hq⟩ := h.union (upair h g (upair h p p))
  refine ⟨q,?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨y,hy,hxy⟩ := (hq x).mp hx
    rcases (upair_spec h g (upair h p p) y).mp hy with rfl | rfl
    · exact Or.inl hxy
    · exact Or.inr (((upair_spec h p p x).mp hxy).elim id id)
  · intro hx
    apply (hq x).mpr
    rcases hx with hx | hxp
    · exact ⟨g,upair_mem h _ _,hx⟩
    · subst x
      exact ⟨upair h p p,upair_mem_right h _ _,upair_mem h _ _⟩

/-- A graph edge is an ordinary internal Kuratowski pair. -/
def Edge (m : W → W → Prop) (g i x : W) : Prop :=
  ∃ p, m p g ∧ IsOPair m i x p

theorem edge_iff (h : ZFCAxioms m) (g i x : W) :
    Edge m g i x ↔ m (opair h i x) g := by
  constructor
  · rintro ⟨p,hp,hs⟩
    rwa [opair_unique h hs] at hp
  · intro hp
    exact ⟨_,hp,opair_spec h i x⟩

theorem edge_singleton (h : ZFCAxioms m) (i x j y : W) :
    Edge m (upair h (opair h i x) (opair h i x)) j y ↔ j = i ∧ y = x := by
  rw [edge_iff]
  constructor
  · intro hp
    exact opair_inj h (((upair_spec h _ _ _).mp hp).elim id id)
  · rintro ⟨rfl,rfl⟩
    exact upair_mem h _ _

theorem edge_insert (h : ZFCAxioms m) {g q i x : W}
    (hq : ∀ z, m z q ↔ m z g ∨ z = opair h i x) (j y : W) :
    Edge m q j y ↔ Edge m g j y ∨ (j = i ∧ y = x) := by
  rw [edge_iff h,edge_iff h,hq]
  exact or_congr Iff.rfl ⟨opair_inj h,by rintro ⟨rfl,rfl⟩; rfl⟩

/-- First-order codes with explicit fresh-name allocation. -/
def pairCode (a b p : Nat) : ZFFormula :=
  let k := max a (max b p) + 1
  .all k ((.mem k p : ZFFormula).iff ((.eq k a : ZFFormula).disj (.eq k b)))

@[simp] theorem eval_pairCode (v : Nat → W) (a b p : Nat) :
    (pairCode a b p).eval m v ↔ IsPair m (v a) (v b) (v p) := by
  have ha : a ≠ max a (max b p) + 1 := by omega
  have hb : b ≠ max a (max b p) + 1 := by omega
  have hp : p ≠ max a (max b p) + 1 := by omega
  simp [pairCode,IsPair,update,ha,hb,hp]

def opairCode (a b p : Nat) : ZFFormula :=
  let k := max a (max b p) + 1
  .ex k (.ex (k+1) ((pairCode a a k).conj
    ((pairCode a b (k+1)).conj (pairCode k (k+1) p))))

@[simp] theorem eval_opairCode (v : Nat → W) (a b p : Nat) :
    (opairCode a b p).eval m v ↔ IsOPair m (v a) (v b) (v p) := by
  have ha : a ≠ max a (max b p) + 1 := by omega
  have hb : b ≠ max a (max b p) + 1 := by omega
  have hp : p ≠ max a (max b p) + 1 := by omega
  have ha' : a ≠ max a (max b p) + 1 + 1 := by omega
  have hb' : b ≠ max a (max b p) + 1 + 1 := by omega
  have hp' : p ≠ max a (max b p) + 1 + 1 := by omega
  have hk : max a (max b p) + 1 ≠ max a (max b p) + 1 + 1 := by omega
  simp [opairCode,IsOPair,update,ha,hb,hp,ha',hb',hp',hk]

def edgeCode (g i x : Nat) : ZFFormula :=
  let k := max g (max i x) + 1
  .ex k ((.mem k g : ZFFormula).conj (opairCode i x k))

@[simp] theorem eval_edgeCode (v : Nat → W) (g i x : Nat) :
    (edgeCode g i x).eval m v ↔ Edge m (v g) (v i) (v x) := by
  have hg : g ≠ max g (max i x) + 1 := by omega
  have hi : i ≠ max g (max i x) + 1 := by omega
  have hx : x ≠ max g (max i x) + 1 := by omega
  simp [edgeCode,Edge,update,hg,hi,hx]

def succCode (i j : Nat) : ZFFormula :=
  let k := max i j + 1
  .all k ((.mem k j : ZFFormula).iff ((.mem k i : ZFFormula).disj (.eq k i)))

@[simp] theorem eval_succCode (v : Nat → W) (i j : Nat) :
    (succCode i j).eval m v ↔ IsSucc m (v i) (v j) := by
  have hi : i ≠ max i j + 1 := by omega
  have hj : j ≠ max i j + 1 := by omega
  simp [succCode,IsSucc,update,hi,hj]

/-- Generic *definable* functional step; its semantic relation is not an
    arbitrary external operation admitted into the ZFC induction schema. -/
structure Step (m : W → W → Prop) where
  rel : W → W → Prop
  code : Nat → Nat → ZFFormula
  correct : ∀ v i j, (code i j).eval m v ↔ rel (v i) (v j)
  total : ∀ x, ∃ y, rel x y
  unique : ∀ x y z, rel x y → rel x z → y = z

/-- Successor is one instance; powerset is another. -/
def successorStep (h : ZFCAxioms m) : Step m where
  rel := IsSucc m
  code := succCode
  correct := eval_succCode
  total := succ_exists h
  unique := fun _ _ _ => succ_unique h

def IsPower (m : W → W → Prop) (x y : W) : Prop :=
  ∀ z, m z y ↔ ∀ a, m a z → m a x

def powerCode (i j : Nat) : ZFFormula :=
  let k := max i j + 1
  .all k ((.mem k j : ZFFormula).iff (.all (k+1) (.imp (.mem (k+1) k) (.mem (k+1) i))))

@[simp] theorem eval_powerCode (v : Nat → W) (i j : Nat) :
    (powerCode i j).eval m v ↔ IsPower m (v i) (v j) := by
  have hi : i ≠ max i j + 1 := by omega
  have hj : j ≠ max i j + 1 := by omega
  have hi' : i ≠ max i j + 1 + 1 := by omega
  have hk : max i j + 1 ≠ max i j + 1 + 1 := by omega
  simp [powerCode,IsPower,update,hi,hj,hi',hk]

def powersetStep (h : ZFCAxioms m) : Step m where
  rel := IsPower m
  code := powerCode
  correct := eval_powerCode
  total := h.power
  unique := fun _ y z hy hz => h.extensionality y z (fun a => (hy a).trans (hz a).symm)

/-- A finite computation through n, inclusive. We only require the graph
    edges to be functional; extraneous non-pair members are irrelevant.
    The exact domain of its edges is the internal successor of n. -/
def AtMost (m : W → W → Prop) (i n : W) : Prop := m i n ∨ i = n

def Run (S : Step m) (zero seed n g : W) : Prop :=
  Edge m g zero seed ∧
  (∀ i, AtMost m i n → ∃ x, Edge m g i x ∧ ∀ y, Edge m g i y → y = x) ∧
  (∀ i x, Edge m g i x → AtMost m i n) ∧
  ∀ i j x y, m i n → IsSucc m i j → Edge m g i x → Edge m g j y → S.rel x y

-- Fixed names: 0 = end index, 1 = seed, 2 = zero, 3 = graph.
-- All other names in the following template are bound.
def runCode (S : Step m) : ZFFormula :=
  let le (i : Nat) := (.mem i 0 : ZFFormula).disj (.eq i 0)
  (edgeCode 3 2 1).conj
    ((ZFFormula.all 4 (.imp (le 4) (.ex 5 ((edgeCode 3 4 5).conj
       (.all 6 (.imp (edgeCode 3 4 6) (.eq 6 5))))))).conj
      ((ZFFormula.all 4 (.all 5 (.imp (edgeCode 3 4 5) (le 4)))).conj
        (.all 4 (.all 5 (.all 6 (.all 7 (.imp (.mem 4 0)
           (.imp (succCode 4 5) (.imp (edgeCode 3 4 6)
              (.imp (edgeCode 3 5 7) (S.code 6 7)))))))))))

@[simp] theorem eval_runCode (S : Step m) (v : Nat → W) :
    (runCode S).eval m v ↔ Run S (v 2) (v 1) (v 0) (v 3) := by
  simp [runCode,Run,AtMost,S.correct,update]

def hasRunCode (S : Step m) : ZFFormula := .ex 3 (runCode S)

@[simp] theorem eval_hasRunCode (S : Step m) (v : Nat → W) :
    (hasRunCode S).eval m v ↔ ∃ g, Run S (v 2) (v 1) (v 0) g := by
  simp [hasRunCode,update]

/-- A run of length zero, represented by one graph edge. -/
theorem run_zero (h : ZFCAxioms m) (S : Step m) (a : W) :
    ∃ g, Run S (zero h) a (zero h) g := by
  let g := upair h (opair h (zero h) a) (opair h (zero h) a)
  have he (i x : W) : Edge m g i x ↔ i = zero h ∧ x = a := edge_singleton h _ _ _ _
  refine ⟨g,(he _ _).mpr ⟨rfl,rfl⟩,?_,?_,?_⟩
  · intro i hi
    have ei : i = zero h := hi.elim (fun hh => False.elim (zero_spec h _ hh)) id
    exact ⟨a,(he i a).mpr ⟨ei,rfl⟩,fun y hy => ((he i y).mp hy).2⟩
  · intro i x hx
    exact Or.inr ((he _ _).mp hx).1
  · intro i j x y hi
    exact False.elim (zero_spec h i hi)

/-- In an ordinal, a successor of an earlier index is still at most n. -/
theorem successor_atMost (h : ZFCAxioms m) {i j n : W}
    (hn : Ordinal m n) (hi : m i n) (hj : IsSucc m i j) : AtMost m j n := by
  have hjord := successor_ordinal (member_ordinal hn hi) hj
  have hsub : ZFOrdinal.Subset m j n := by
    intro z hz
    rcases (hj z).mp hz with hz | rfl
    · exact hn.1 i z hi hz
    · exact hi
  by_cases e : j = n
  · exact Or.inr e
  · exact Or.inl (proper_subset_mem h hjord hn hsub e)

/-- Extend a computation by one edge, using a genuine internal insertion.
    No assumption of external well-foundedness of the source model is made. -/
theorem run_extend (h : ZFCAxioms m) (S : Step m) {a n g : W}
    (hn : Ordinal m n) (hg : Run S (zero h) a n g) :
    ∃ q, Run S (zero h) a (succ h n) q := by
  obtain ⟨x,hx,_⟩ := hg.2.1 n (Or.inr rfl)
  obtain ⟨y,hy⟩ := S.total x
  let k := succ h n
  obtain ⟨q,hq⟩ := insert_exists h g (opair h k y)
  have he (i z : W) : Edge m q i z ↔ Edge m g i z ∨ (i = k ∧ z = y) := edge_insert h hq i z
  have hk_not : ¬ AtMost m k n := by
    intro hh
    have hnk : m n k := (succ_spec h n n).mpr (Or.inr rfl)
    rcases hh with hh | eq
    · exact no_self_mem h n (hn.1 k n hh hnk)
    · exact no_self_mem h n (eq ▸ hnk)
  have old_not_new {i : W} (hi : AtMost m i n) : i ≠ k := by
    intro e; exact hk_not (e ▸ hi)
  have atMost_split (i : W) : AtMost m i k ↔ AtMost m i n ∨ i = k := by
    change (m i (succ h n) ∨ i = k) ↔ _
    exact or_congr (succ_spec h n i) Iff.rfl
  have oldEdge {i z : W} (hi : AtMost m i n) (hz : Edge m q i z) : Edge m g i z := by
    rcases (he i z).mp hz with hz | hz
    · exact hz
    · exact False.elim (old_not_new hi hz.1)
  refine ⟨q,(he _ _).mpr (Or.inl hg.1),?_,?_,?_⟩
  · intro i hi
    rcases (atMost_split i).mp hi with hi | rfl
    · obtain ⟨z,hz,hu⟩ := hg.2.1 i hi
      exact ⟨z,(he _ _).mpr (Or.inl hz),fun w hw => hu w (oldEdge hi hw)⟩
    · refine ⟨y,(he _ _).mpr (Or.inr ⟨rfl,rfl⟩),?_⟩
      intro z hz
      rcases (he _ _).mp hz with hz | hz
      · exact False.elim (hk_not (hg.2.2.1 _ _ hz))
      · exact hz.2
  · intro i z hz
    apply (atMost_split i).mpr
    rcases (he _ _).mp hz with hz | hz
    · exact Or.inl (hg.2.2.1 i z hz)
    · exact Or.inr hz.1
  · intro i j z w hi hj hz hw
    rcases (succ_spec h n i).mp hi with hi | hin
    · exact hg.2.2.2 i j z w hi hj (oldEdge (Or.inl hi) hz)
        (oldEdge (successor_atMost h hn hi hj) hw)
    · subst i
      have ej : j = k := succ_unique h hj (succ_spec h n)
      subst j
      have hxz : z = x := by
        obtain ⟨v,hv,hu⟩ := hg.2.1 n (Or.inr rfl)
        exact (hu z (oldEdge (Or.inr rfl) hz)).trans (hu x hx).symm
      have hyw : w = y := by
        rcases (he _ _).mp hw with hw | hw
        · exact False.elim (hk_not (hg.2.2.1 _ _ hw))
        · exact hw.2
      rw [hxz,hyw]
      exact hy

/-- Internal finite recursion: a run exists for *every* natural of the model,
    including its nonstandard naturals. The only induction used is the
    previously proved first-order omega induction schema. -/
theorem run_exists (h : ZFCAxioms m) (S : Step m) {O : W} (hO : IsOmega m O)
    (a : W) : ∀ n, m n O → ∃ g, Run S (zero h) a n g := by
  let v : Nat → W := fun i => if i = 2 then zero h else a
  have hv (n : W) : (hasRunCode S).eval m (update v 0 n) ↔ ∃ g, Run S (zero h) a n g := by
    simp [v,update]
  have hb := (hv _).mpr (run_zero h S a)
  have hs (n : W) (hn : m n O) (hp : (hasRunCode S).eval m (update v 0 n)) :
      (hasRunCode S).eval m (update v 0 (succ h n)) := by
    obtain ⟨g,hg⟩ := (hv _).mp hp
    exact (hv _).mpr (run_extend h S (omega_member_ordinal h hO n hn) hg)
  intro n hn
  exact (hv n).mp (formula_induction h hO (hasRunCode S) v 0 hb hs n hn)


/-- If the next index is in the domain of a run, its predecessor is
    strictly below the endpoint. -/
theorem predecessor_below (h : ZFCAxioms m) {i n : W}
    (hn : Ordinal m n) (hi : AtMost m (succ h i) n) : m i n := by
  have hm : m i (succ h i) := (succ_spec h i i).mpr (Or.inr rfl)
  rcases hi with hi | hi
  · exact hn.1 _ _ hi hm
  · exact hi ▸ hm

def agreeCode : ZFFormula := .all 3 (.all 4
  (.imp (edgeCode 1 0 3) (.imp (edgeCode 2 0 4) (.eq 3 4))))

@[simp] theorem eval_agreeCode (v : Nat → W) :
    agreeCode.eval m v ↔ ∀ x y, Edge m (v 1) (v 0) x → Edge m (v 2) (v 0) y → x = y := by
  simp [agreeCode,update]

/-- Two finite computations agree on every common internal natural index.
    This is internal first-order induction, not an external induction up
    to a potentially nonstandard endpoint. -/
theorem run_agree (h : ZFCAxioms m) (S : Step m) {O : W} (hO : IsOmega m O)
    {a n k g q : W} (hn : m n O) (hk : m k O)
    (hg : Run S (zero h) a n g) (hq : Run S (zero h) a k q) :
    ∀ i, m i O → ∀ x y, Edge m g i x → Edge m q i y → x = y := by
  let v : Nat → W := fun l => if l = 1 then g else q
  have hv (i : W) : agreeCode.eval m (update v 0 i) ↔
      ∀ x y, Edge m g i x → Edge m q i y → x = y := by
    simp [v,update]
  have hb : agreeCode.eval m (update v 0 (zero h)) := by
    apply (hv _).mpr
    intro x y hx hy
    obtain ⟨z,_,hu⟩ := hg.2.1 (zero h) (hg.2.2.1 _ _ hg.1)
    obtain ⟨w,_,hw⟩ := hq.2.1 (zero h) (hq.2.2.1 _ _ hq.1)
    exact ((hu x hx).trans (hu a hg.1).symm).trans ((hw y hy).trans (hw a hq.1).symm).symm
  have hs (i : W) (_ : m i O) (ih : agreeCode.eval m (update v 0 i)) :
      agreeCode.eval m (update v 0 (succ h i)) := by
    apply (hv _).mpr
    intro x y hx hy
    have hi1 := predecessor_below h (omega_member_ordinal h hO n hn) (hg.2.2.1 _ _ hx)
    have hi2 := predecessor_below h (omega_member_ordinal h hO k hk) (hq.2.2.1 _ _ hy)
    obtain ⟨b,hb,_⟩ := hg.2.1 i (Or.inl hi1)
    obtain ⟨c,hc,_⟩ := hq.2.1 i (Or.inl hi2)
    have e := (hv i).mp ih b c hb hc
    have h1 := hg.2.2.2 i (succ h i) b x hi1 (succ_spec h i) hb hx
    have h2 := hq.2.2.2 i (succ h i) c y hi2 (succ_spec h i) hc hy
    exact S.unique b x y h1 (e.symm ▸ h2)
  intro i hi
  exact (hv i).mp (formula_induction h hO agreeCode v 0 hb hs i hi)

/-- The graph witness may not be unique (irrelevant junk is allowed), but
    the output at the final index is unique. -/
def Value (S : Step m) (zero a n x : W) : Prop :=
  ∃ g, Run S zero a n g ∧ Edge m g n x

def valueCode (S : Step m) : ZFFormula := .ex 3 ((runCode S).conj (edgeCode 3 0 4))

@[simp] theorem eval_valueCode (S : Step m) (v : Nat → W) :
    (valueCode S).eval m v ↔ Value S (v 2) (v 1) (v 0) (v 4) := by
  simp [valueCode,Value,update]

theorem value_exists_unique (h : ZFCAxioms m) (S : Step m) {O : W} (hO : IsOmega m O)
    (a n : W) (hn : m n O) : ∃ x, Value S (zero h) a n x ∧
      ∀ y, Value S (zero h) a n y → y = x := by
  obtain ⟨g,hg⟩ := run_exists h S hO a n hn
  obtain ⟨x,hx,_⟩ := hg.2.1 n (Or.inr rfl)
  refine ⟨x,⟨g,hg,hx⟩,?_⟩
  rintro y ⟨q,hq,hy⟩
  exact run_agree h S hO hn hn hq hg n hn y x hy hx

noncomputable def iterate (h : ZFCAxioms m) (S : Step m) (O a n : W)
    (hO : IsOmega m O) (hn : m n O) : W :=
  Classical.choose (value_exists_unique h S hO a n hn)

theorem iterate_spec (h : ZFCAxioms m) (S : Step m) (O a n : W)
    (hO : IsOmega m O) (hn : m n O) : Value S (zero h) a n (iterate h S O a n hO hn) :=
  (Classical.choose_spec (value_exists_unique h S hO a n hn)).1

/-- Replacement gives the actual internal range of all finite iterates. -/
theorem range_exists (h : ZFCAxioms m) (S : Step m) {O : W} (hO : IsOmega m O) (a : W) :
    ∃ r, ∀ x, m x r ↔ ∃ n, m n O ∧ Value S (zero h) a n x := by
  let v : Nat → W := fun i => if i = 2 then zero h else a
  have hv (n x : W) : (valueCode S).eval m (update (update v 0 n) 4 x) ↔
      Value S (zero h) a n x := by
    simp [v,update]
  obtain ⟨r,hr⟩ := h.replacement (valueCode S) v 0 4 O (by decide) (by
    intro n hn
    obtain ⟨x,hx,hu⟩ := value_exists_unique h S hO a n hn
    exact ⟨x,(hv n x).mpr hx,fun y hy => hu y ((hv n y).mp hy)⟩)
  exact ⟨r,fun x => (hr x).trans (exists_congr (fun n => and_congr Iff.rfl (hv n x)))⟩

/-- The initial value occurs, and a computation's successor value really
    is the image of its previous value under the specified relation. -/
theorem value_zero (h : ZFCAxioms m) (S : Step m) (a : W) : Value S (zero h) a (zero h) a := by
  obtain ⟨g,hg⟩ := run_zero h S a
  exact ⟨g,hg,hg.1⟩

theorem value_next (h : ZFCAxioms m) (S : Step m) {O : W} (hO : IsOmega m O)
    {a n x y : W} (hn : m n O) (hx : Value S (zero h) a n x) (hy : S.rel x y) :
    Value S (zero h) a (succ h n) y := by
  obtain ⟨g,hg,hgx⟩ := hx
  obtain ⟨q,hq⟩ := run_extend h S (omega_member_ordinal h hO n hn) hg
  have hnk : m n (succ h n) := (succ_spec h n n).mpr (Or.inr rfl)
  obtain ⟨w,hw,_⟩ := hq.2.1 n (Or.inl hnk)
  obtain ⟨z,hz,_⟩ := hq.2.1 (succ h n) (Or.inr rfl)
  obtain ⟨k,hk,hks⟩ := hO.1.2 n hn
  have hsn : m (succ h n) O := (succ_unique h hks (succ_spec h n)) ▸ hk
  have ex := run_agree h S hO hn hsn hg hq n hn x w hgx hw
  have hzrel := hq.2.2.2 n (succ h n) w z hnk (succ_spec h n) hw hz
  have ez := S.unique x z y (ex.symm ▸ hzrel) hy
  exact ⟨q,hq,ez ▸ hz⟩


/-- An invariant must have a genuine parameter-free first-order definition.
    Parameters can be added in a separate specialization when needed. -/
structure Invariant (m : W → W → Prop) where
  prop : W → Prop
  code : Nat → ZFFormula
  correct : ∀ v i, (code i).eval m v ↔ prop (v i)

def invariantCode (S : Step m) (P : Invariant m) : ZFFormula :=
  .all 4 (.imp (valueCode S) (P.code 4))

@[simp] theorem eval_invariantCode (S : Step m) (P : Invariant m) (v : Nat → W) :
    (invariantCode S P).eval m v ↔ ∀ x, Value S (v 2) (v 1) (v 0) x → P.prop x := by
  simp [invariantCode,P.correct,update]

/-- Definable inductive invariants hold at all internal finite iterations. -/
theorem value_invariant (h : ZFCAxioms m) (S : Step m) (P : Invariant m)
    {O : W} (hO : IsOmega m O) (a : W) (ha : P.prop a)
    (step : ∀ x y, P.prop x → S.rel x y → P.prop y) :
    ∀ n, m n O → ∀ x, Value S (zero h) a n x → P.prop x := by
  let v : Nat → W := fun i => if i = 2 then zero h else a
  have hv (n : W) : (invariantCode S P).eval m (update v 0 n) ↔
      ∀ x, Value S (zero h) a n x → P.prop x := by
    simp [v,update]
  have hz : m (zero h) O := numeral_in_inductive h hO.1 0
  have hb : (invariantCode S P).eval m (update v 0 (zero h)) := by
    apply (hv _).mpr
    intro x hx
    obtain ⟨z,_,hu⟩ := value_exists_unique h S hO a (zero h) hz
    have e := (hu x hx).trans (hu a (value_zero h S a)).symm
    exact e.symm ▸ ha
  have hs (n : W) (hn : m n O) (ih : (invariantCode S P).eval m (update v 0 n)) :
      (invariantCode S P).eval m (update v 0 (succ h n)) := by
    apply (hv _).mpr
    intro x hx
    obtain ⟨y,hy,_⟩ := value_exists_unique h S hO a n hn
    obtain ⟨z,hzrel⟩ := S.total y
    have hzval := value_next h S hO hn hy hzrel
    obtain ⟨k,hk,hks⟩ := hO.1.2 n hn
    have hsn : m (succ h n) O := (succ_unique h hks (succ_spec h n)) ▸ hk
    obtain ⟨w,_,hu⟩ := value_exists_unique h S hO a (succ h n) hsn
    have e := (hu x hx).trans (hu z hzval).symm
    exact e.symm ▸ step y z ((hv n).mp ih y hy) hzrel
  intro n hn
  exact (hv n).mp (formula_induction h hO (invariantCode S P) v 0 hb hs n hn)

/-- A useful concrete specialization for the rank-cut route. A powerset
    of a transitive set is transitive, and the original set is contained in it. -/
theorem transitive_power {a b : W} (ha : Transitive m a) (hb : IsPower m a b) :
    Transitive m b := by
  intro x y hx hy
  apply (hb y).mpr
  intro z hz
  exact ha y z ((hb x).mp hx y hy) hz

theorem subset_power {a b : W} (ha : Transitive m a) (hb : IsPower m a b) :
    ZFOrdinal.Subset m a b := by
  intro x hx
  apply (hb x).mpr
  intro y hy
  exact ha x y hx hy

def transitiveAtCode (i : Nat) : ZFFormula :=
  let k := i+1
  .all k (.all (k+1) (.imp (.mem k i) (.imp (.mem (k+1) k) (.mem (k+1) i))))

@[simp] theorem eval_transitiveAtCode (v : Nat → W) (i : Nat) :
    (transitiveAtCode i).eval m v ↔ Transitive m (v i) := by
  have h1 : i ≠ i+1 := by omega
  have h2 : i ≠ i+1+1 := by omega
  have h3 : i+1 ≠ i+1+1 := by omega
  simp [transitiveAtCode,Transitive,update,h1,h2,h3]

def transitiveInvariant : Invariant m where
  prop := Transitive m
  code := transitiveAtCode
  correct := eval_transitiveAtCode

theorem power_iterates_transitive (h : ZFCAxioms m) {O a : W} (hO : IsOmega m O)
    (ha : Transitive m a) (n : W) (hn : m n O) (x : W)
    (hx : Value (powersetStep h) (zero h) a n x) : Transitive m x :=
  value_invariant h (powersetStep h) transitiveInvariant hO a ha
    (fun _ _ h1 h2 => transitive_power h1 h2) n hn x hx

end ZFFiniteRecursion
end NFUTopos
