import Holmes.ModelAssembly

/-! Source weakening: finite LR instances suffice to select an external
    increasing sequence of actual ranks, using only internal Separation and
    Foundation. No internal Replacement for the sequence is asserted. -/
namespace Holmes.ModelTheory
universe u

/-- A chain of n+1 good ranks ending at r. -/
def ChainEnd {U : Type u} (E : U → U → Prop) (Good : U → Prop) : Nat → U → Prop
  | 0, r => Good r
  | n+1, r => Good r ∧ ∃ q, ChainEnd E Good n q ∧ E q r

def chainEndFormula {A : Type u} (goodAt : Nat → Formula A) : Nat → Nat → Formula A
  | 0, i => goodAt i
  | n+1, i => .and (goodAt i) (.ex (i+1)
      (.and (.mem (v (i+1)) (v i)) (chainEndFormula goodAt n (i+1))))

theorem chainEnd_good {U : Type u} {E : U → U → Prop} {Good : U → Prop}
    (n : Nat) (r : U) (h : ChainEnd E Good n r) : Good r := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem chainEnd_eval {U : Type u} (M : Recovered U) (Good : U → Prop)
    (goodAt : Nat → Formula U)
    (adequate : ∀ i (ρ : Val U), (goodAt i).eval M.E M.pair ρ ↔ Good (ρ i))
    (n i : Nat) (ρ : Val U) :
    (chainEndFormula goodAt n i).eval M.E M.pair ρ ↔ ChainEnd M.E Good n (ρ i) := by
  induction n generalizing i ρ with
  | zero => exact adequate i ρ
  | succ n ih =>
    simp [chainEndFormula,ChainEnd,Formula.eval,Term.eval,adequate,ih,put,show i ≠ i+1 by omega,and_comm]

/-- Foundation here is the internal axiom for represented nonempty sets. -/
def InternalFoundation {U : Type u} (M : Recovered U) : Prop :=
  ∀ a, (∃ x, M.E x a) → ∃ x, M.E x a ∧ ∀ y, M.E y a → ¬ M.E y x

/-- A definable nonempty subclass of linearly membership-ordered transitive
    ranks has a least member. Separation is performed inside one rank. -/
theorem least_definable_rank {U : Type u} (M : Recovered U) (P : U → Prop)
    (φ : Formula U) (adequate : ∀ ρ : Val U, φ.eval M.E M.pair ρ ↔ P (ρ 0))
    (foundation : InternalFoundation M)
    (linear : ∀ x y, P x → P y → x = y ∨ M.E x y ∨ M.E y x)
    (transitive : ∀ r, P r → ∀ x y, M.E x y → M.E y r → M.E x r)
    (nonempty : ∃ r, P r) : ∃ r, P r ∧ ∀ s, P s → r = s ∨ M.E r s := by
  classical
  obtain ⟨r,hr⟩ := nonempty
  obtain ⟨a,ha⟩ := M.separate r φ P adequate
  by_cases hn : ∃ x, M.E x a
  · obtain ⟨x,hx,hmin⟩ := foundation a hn
    have hx' := (ha x).1 hx
    refine ⟨x,hx'.2,fun s hs => ?_⟩
    rcases linear x s hx'.2 hs with he | he | he
    · exact Or.inl he
    · exact Or.inr he
    · exact False.elim (hmin s ((ha s).2 ⟨transitive r hr s x he hx'.1,hs⟩) he)
  · refine ⟨r,hr,fun s hs => ?_⟩
    rcases linear r s hr hs with he | he | he
    · exact Or.inl he
    · exact Or.inr he
    · exact False.elim (hn ⟨s,(ha s).2 ⟨he,hs⟩⟩)

/-- LR supplies nonempty finite-chain endpoint classes. Their successive least
    members give a metatheoretic sequence. It need not be a source set. -/
theorem increasing_seed_from_LR {U : Type u} (M : Recovered U)
    (Good : U → Prop) (goodAt : Nat → Formula U)
    (adequate : ∀ i (ρ : Val U), (goodAt i).eval M.E M.pair ρ ↔ Good (ρ i))
    (foundation : InternalFoundation M)
    (linear : ∀ x y, Good x → Good y → x = y ∨ M.E x y ∨ M.E y x)
    (closed : ∀ r, Good r → ClosedRank M r)
    (LR : ∀ n, ∃ r, ChainEnd M.E Good n r) :
    ∃ seed : Nat → U, (∀ n, Good (seed n)) ∧ ∀ i j, i < j → M.E (seed i) (seed j) := by
  classical
  have least (n : Nat) : ∃ r, ChainEnd M.E Good n r ∧
      ∀ s, ChainEnd M.E Good n s → r = s ∨ M.E r s :=
    least_definable_rank M _ (chainEndFormula goodAt n 0) (chainEnd_eval M Good goodAt adequate n 0)
      foundation (fun x y hx hy => linear x y (chainEnd_good n x hx) (chainEnd_good n y hy))
      (fun r hr => (closed r (chainEnd_good n r hr)).transitive) (LR n)
  let seed (n : Nat) : U := Classical.choose (least n)
  have spec (n : Nat) := Classical.choose_spec (least n)
  have good (n : Nat) : Good (seed n) := chainEnd_good n _ (spec n).1
  have step (n : Nat) : M.E (seed n) (seed (n+1)) := by
    obtain ⟨q,hq,he⟩ := (spec (n+1)).1.2
    rcases (spec n).2 q hq with eq | lt
    · change seed n = q at eq
      rw [eq]
      exact he
    · exact (closed _ (good (n+1))).transitive _ _ lt he
  refine ⟨seed,good,?_⟩
  intro i j h
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    by_cases eq : i = j
    · subst i; exact step j
    · exact (closed _ (good (j+1))).transitive _ _ (ih i (by omega)) (step j)

/-- A represented least-element order on the union of the family produces a
    transversal by Separation. No collection of chosen elements by Replacement. -/
theorem choiceSets_of_internalWellOrders {U : Type u} (M : Recovered U)
    (wo : AllInternalWellOrders M) : HasChoiceSets M.E (fun _ => True) := by
  intro family _ hn _hd
  obtain ⟨order,cmp,min⟩ := wo (M.union family)
  let φ : Formula U := .ex 1 (.and (.mem (v 1) (k family))
    (.and (.mem (v 0) (v 1)) (.all 2 (.imp (.mem (v 2) (v 1))
      (.not (.mem (.pair (v 2) (v 0)) (k order)))))))
  let P (x : U) := ∃ a, M.E a family ∧ M.E x a ∧ ∀ y, M.E y a → ¬ M.Edge order y x
  obtain ⟨selected,hs⟩ := M.separate (M.union family) φ P (by
    intro ρ; simp [φ,P,Recovered.Edge,Formula.eval,Term.eval,put])
  -- A transversal requires the disjointness hypothesis to identify the set
  -- from which a selected element was chosen.
  refine ⟨selected,trivial,?_,?_⟩
  · intro x hx
    exact (M.mem_union _ _).1 ((hs x).1 hx).1
  · intro a ha
    have sub : M.Sub a (M.union family) := fun x hx => (M.mem_union _ _).2 ⟨a,ha,hx⟩
    obtain ⟨x,hx,hmin⟩ := min a sub (hn a ha).2
    have hxu := sub x hx
    refine ⟨x,hx,(hs x).2 ⟨hxu,a,ha,hx,hmin⟩,?_⟩
    intro y hy hys
    obtain ⟨b,hb,hyb,hminb⟩ := ((hs y).1 hys).2
    have hab := _hd a b y ha hb hy hyb
    subst b
    rcases cmp y x (sub y hy) hxu with eq | lt | lt
    · exact eq
    · exact False.elim (hmin y hy lt)
    · exact False.elim (hminb x hx lt)

/-- Semantic bridge for ZC + Rank + LR. `rankAdequate`, `rankClosed`,
    `rankInfinity`, `rankLinear` are the still-to-be-formalized consequences
    of the actual rank-history formula and the Zermelo axioms. This is not a
    syntactic consistency hypothesis. -/
noncomputable def sourceSeeds_of_ZC_LR {U : Type u} (M : Recovered U)
    (rankAdequate : ∀ i (ρ : Val U), (LimitRankSyntax.goodAt i).eval M.E M.pair ρ ↔ LimitRankSyntax.Holds M (ρ i))
    (foundation : InternalFoundation M)
    (rankLinear : ∀ x y, LimitRankSyntax.Holds M x → LimitRankSyntax.Holds M y → x = y ∨ M.E x y ∨ M.E y x)
    (rankClosed : ∀ r, LimitRankSyntax.Holds M r → ClosedRank M r)
    (rankInfinity : ∀ r, LimitRankSyntax.Holds M r → InductiveIn M r)
    (LR : ∀ n, ∃ r, ChainEnd M.E (LimitRankSyntax.Holds M) n r)
    (wellOrder : AllInternalWellOrders M) : SourceSeeds M := by
  let h := increasing_seed_from_LR M (LimitRankSyntax.Holds M) LimitRankSyntax.goodAt
    rankAdequate foundation rankLinear rankClosed LR
  let seed := Classical.choose h
  have spec := Classical.choose_spec h
  refine ⟨seed,spec.1,fun n => rankClosed _ (spec.1 n),fun n => rankInfinity _ (spec.1 n),
    spec.2,choiceSets_of_internalWellOrders M wellOrder,wellOrder,?_⟩
  intro x y hxy hyx
  let a := M.upair x y
  have hx : M.E x a := (M.mem_upair _ _ _).2 (Or.inl rfl)
  have hy : M.E y a := (M.mem_upair _ _ _).2 (Or.inr rfl)
  obtain ⟨z,hz,hmin⟩ := foundation a ⟨x,hx⟩
  rcases (M.mem_upair _ _ _).1 hz with rfl | rfl
  · exact hmin y hy hyx
  · exact hmin x hx hxy

end Holmes.ModelTheory
