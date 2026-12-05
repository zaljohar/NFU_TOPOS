import Holmes.ZCSourceSyntax

/-! Source extraction for ZC+LR in the definitional Kuratowski language.
The input is satisfaction of the actual source sentences in a nonempty
carrier, not a Recovered structure or an assumed Separation operation.
The remaining external completeness step must construct this model.
-/
namespace Holmes.ModelTheory.ZCSourceSyntax
open Holmes
universe u

/-- Exact subfamily of the preceding source specification: Rank is omitted.
All other sentences, including the LR scheme, are unchanged. -/
inductive ZCLRAxiom : Sentence → Prop where
  | ext : ZCLRAxiom extSentence
  | empty : ZCLRAxiom emptySentence
  | pair : ZCLRAxiom pairSentence
  | union : ZCLRAxiom unionSentence
  | power : ZCLRAxiom powerSentence
  | infinity : ZCLRAxiom infinitySentence
  | foundation : ZCLRAxiom foundationSentence
  | choice : ZCLRAxiom choiceSentence
  | separation (φ : Sentence) : ZCLRAxiom (separationSentence φ)
  | LR (n : Nat) : ZCLRAxiom (LRsentence n)

theorem ZCLRAxiom.toOld {φ : Sentence} (h : ZCLRAxiom φ) : SourceAxiom φ := by
  cases h with
  | ext => exact .ext
  | empty => exact .empty
  | pair => exact .pair
  | union => exact .union
  | power => exact .power
  | infinity => exact .infinity
  | foundation => exact .foundation
  | choice => exact .choice
  | separation φ => exact .separation φ
  | LR n => exact .LR n

abbrev liftSentence {U : Type u} (φ : Sentence) : Formula U := φ.map Empty.elim

/-- The pair symbol is definitional: this predicate uses membership alone
    to assert its exact Kuratowski extension, not an arbitrary pair operation. -/
def IsUPair {U : Type u} (E : U → U → Prop) (a b p : U) : Prop :=
  ∀ x, E x p ↔ x = a ∨ x = b

def IsKuratowski {U : Type u} (E : U → U → Prop) (a b p : U) : Prop :=
  ∃ s t, IsUPair E a a s ∧ IsUPair E a b t ∧ IsUPair E s t p

structure SourceModel (U : Type u) where
  point : U
  E : U → U → Prop
  pair : U → U → U
  pair_def : ∀ a b, IsKuratowski E a b (pair a b)
  satisfies : ∀ φ, ZCLRAxiom φ → ∀ ρ : Val U, (liftSentence φ).eval E pair ρ

namespace SourceModel
variable {U : Type u} (N : SourceModel U)

theorem extensional {a b : U} (h : ∀ x, N.E x a ↔ N.E x b) : a = b := by
  have he := N.satisfies _ ZCLRAxiom.ext (fun _ => N.point)
  simp [extSentence,liftSentence,Formula.map,Term.map,Formula.eval,Term.eval,put] at he
  exact he a b h

theorem empty_exists : ∃ e, ∀ x, ¬ N.E x e := by
  simpa [emptySentence,liftSentence,Formula.map,Term.map,Formula.eval,Term.eval,put] using
    N.satisfies _ ZCLRAxiom.empty (fun _ => N.point)

theorem upair_exists (a b : U) : ∃ p, IsUPair N.E a b p := by
  have h := N.satisfies _ ZCLRAxiom.pair (fun _ => N.point)
  simp [pairSentence,liftSentence,Formula.map,Term.map,Formula.eval,Term.eval,put] at h
  exact h a b

theorem union_exists (a : U) : ∃ p, ∀ x, N.E x p ↔ ∃ b, N.E b a ∧ N.E x b := by
  have h := N.satisfies _ ZCLRAxiom.union (fun _ => N.point)
  simp [unionSentence,liftSentence,Formula.map,Term.map,Formula.eval,Term.eval,put] at h
  exact h a

theorem power_exists (a : U) : ∃ p, ∀ x, N.E x p ↔ ∀ y, N.E y x → N.E y a := by
  have h := N.satisfies _ ZCLRAxiom.power (fun _ => N.point)
  simp [powerSentence,liftSentence,Formula.map,Term.map,Formula.eval,Term.eval,put] at h
  exact h a

noncomputable def empty : U := Classical.choose N.empty_exists
noncomputable def upair (a b : U) : U := Classical.choose (N.upair_exists a b)
noncomputable def union (a : U) : U := Classical.choose (N.union_exists a)
noncomputable def power (a : U) : U := Classical.choose (N.power_exists a)

theorem mem_empty (x : U) : ¬ N.E x N.empty := Classical.choose_spec N.empty_exists x

theorem mem_upair (x a b : U) : N.E x (N.upair a b) ↔ x = a ∨ x = b :=
  Classical.choose_spec (N.upair_exists a b) x

theorem mem_union (x a : U) : N.E x (N.union a) ↔ ∃ b, N.E b a ∧ N.E x b :=
  Classical.choose_spec (N.union_exists a) x

theorem mem_power (x a : U) : N.E x (N.power a) ↔ ∀ y, N.E y x → N.E y a :=
  Classical.choose_spec (N.power_exists a) x

theorem pair_correct (a b : U) : N.pair a b = N.upair (N.upair a a) (N.upair a b) := by
  obtain ⟨s,t,hs,ht,hp⟩ := N.pair_def a b
  have es : s = N.upair a a := N.extensional (fun x => (hs x).trans (N.mem_upair x a a).symm)
  have et : t = N.upair a b := N.extensional (fun x => (ht x).trans (N.mem_upair x a b).symm)
  subst s; subst t
  exact N.extensional (fun x => (hp x).trans (N.mem_upair x _ _).symm)

end SourceModel

/-! Eliminate actual element parameters from a separation instance. Bound
names need not be globally unique: the offset is above ALL names, so the
translation cannot capture a parameter, even under shadowing. -/
namespace ParamElim

def termBound {A : Type u} : Term A → Nat
  | .var i => i
  | .par _ => 0
  | .pair a b => max (termBound a) (termBound b)

def formulaBound {A : Type u} : Formula A → Nat
  | .eq a b | .mem a b => max (termBound a) (termBound b)
  | .bot => 0
  | .and a b | .or a b | .imp a b | .iff a b => max (formulaBound a) (formulaBound b)
  | .not a => formulaBound a
  | .all i a | .ex i a => max i (formulaBound a)

def encodeTerm {A : Type u} (name : A → Nat) : Term A → Term Empty
  | .var i => .var i
  | .par a => .var (name a)
  | .pair a b => .pair (encodeTerm name a) (encodeTerm name b)

def encode {A : Type u} (name : A → Nat) : Formula A → Sentence
  | .eq a b => .eq (encodeTerm name a) (encodeTerm name b)
  | .mem a b => .mem (encodeTerm name a) (encodeTerm name b)
  | .bot => .bot
  | .and a b => .and (encode name a) (encode name b)
  | .or a b => .or (encode name a) (encode name b)
  | .imp a b => .imp (encode name a) (encode name b)
  | .iff a b => .iff (encode name a) (encode name b)
  | .not a => .not (encode name a)
  | .all i a => .all i (encode name a)
  | .ex i a => .ex i (encode name a)

theorem term_encode_eval {U : Type u} (q : U → U → U) (t : Term U)
    (name : U → Nat) (ρ σ : Val U) (b : Nat)
    (hb : termBound t < b) (hv : ∀ i, i < b → σ i = ρ i)
    (hp : ∀ a, a ∈ t.params → σ (name a) = a) :
    ((encodeTerm name t).map Empty.elim).eval q σ = t.eval q ρ := by
  induction t with
  | var i => exact hv i hb
  | par a => exact hp a (by simp [Term.params])
  | pair t s ht hs =>
    simp only [encodeTerm,Term.map,Term.eval]
    have hbt : termBound t < b := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hb
    have hbs : termBound s < b := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hb
    rw [ht hbt (fun a ha => hp a (by simp [Term.params,ha])),
        hs hbs (fun a ha => hp a (by simp [Term.params,ha]))]

theorem encode_eval {U : Type u} (E : U → U → Prop) (q : U → U → U)
    (φ : Formula U) (name : U → Nat) (b : Nat)
    (hb : formulaBound φ < b) (fresh : ∀ a, b ≤ name a)
    (ρ σ : Val U) (hv : ∀ i, i < b → σ i = ρ i)
    (hp : ∀ a, a ∈ φ.params → σ (name a) = a) :
    (liftSentence (encode name φ)).eval E q σ ↔ φ.eval E q ρ := by
  induction φ generalizing ρ σ with
  | eq t s | mem t s =>
    have ht : termBound t < b := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hb
    have hs : termBound s < b := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hb
    simp only [encode,liftSentence,Formula.map,Formula.eval]
    rw [term_encode_eval q t name ρ σ b ht hv (fun a ha => hp a (by simp [Formula.params,ha])),
        term_encode_eval q s name ρ σ b hs hv (fun a ha => hp a (by simp [Formula.params,ha]))]
  | bot => rfl
  | and p r ihp ihr | or p r ihp ihr | imp p r ihp ihr | iff p r ihp ihr =>
    have hbp : formulaBound p < b := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hb
    have hbr : formulaBound r < b := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hb
    have ep := ihp hbp ρ σ hv (fun a ha => hp a (by simp [Formula.params,ha]))
    have er := ihr hbr ρ σ hv (fun a ha => hp a (by simp [Formula.params,ha]))
    simp only [encode,liftSentence,Formula.map,Formula.eval] at ep er ⊢
    first | exact and_congr ep er | exact or_congr ep er | exact imp_congr ep er | exact iff_congr ep er
  | not p ih => exact not_congr (ih hb ρ σ hv hp)
  | all i p ih | ex i p ih =>
    have hi : i < b := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hb
    have hbp : formulaBound p < b := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hb
    have e (x : U) := ih hbp (put ρ i x) (put σ i x)
      (fun j hj => by by_cases h : j = i <;> simp [put,h,hv j hj])
      (fun a ha => by
        have hn : name a ≠ i := by have := fresh a; omega
        simpa [put,hn] using hp a ha)
    first | exact forall_congr' e | exact exists_congr e

/-- Parameter coding only has to be injective on the finite parameter list.
No global injection of the source universe into the natural numbers is used. -/
theorem eliminate_params {U : Type u} (φ : Formula U) (ρ : Val U) :
    ∃ ψ : Sentence, ∃ σ : Val U,
      ∀ (E : U → U → Prop) (q : U → U → U) (x : U),
        (liftSentence ψ).eval E q (put σ 0 x) ↔ φ.eval E q (put ρ 0 x) := by
  classical
  let b := formulaBound φ + 1
  obtain ⟨n,a,ha⟩ := finite_cover (ρ 0) φ.params
  let index (p : U) : Fin (n+1) := if h : ∃ j, a j = p then Classical.choose h else 0
  let name (p : U) : Nat := b + (index p).val
  let σ : Val U := fun i => if h : i < b then ρ i else
    if h' : i-b < n+1 then a ⟨i-b,h'⟩ else ρ 0
  refine ⟨encode name φ,σ,?_⟩
  intro E q x
  apply encode_eval E q φ name b (by omega) (fun p => by dsimp [name]; omega)
  · intro i hi
    by_cases he : i = 0 <;> simp [put,he,σ,hi]
  · intro p hp
    have hi : a (index p) = p := by
      dsimp [index]
      rw [dif_pos (ha p hp)]
      exact Classical.choose_spec (ha p hp)
    have hge : b ≤ name p := by dsimp [name]; omega
    have hnz : name p ≠ 0 := by dsimp [b] at hge; omega
    have hsub : name p - b = (index p).val := by dsimp [name]; omega
    simpa [put,hnz,σ,show ¬ name p < b from Nat.not_lt.mpr hge,hsub,(index p).isLt] using hi

end ParamElim

namespace SourceModel
variable {U : Type u} (N : SourceModel U)

/-- Agreement below a bound containing all variable names, including binders. -/
theorem term_agree (t : Term U) (ρ σ : Val U)
    (h : ∀ i, i ≤ ParamElim.termBound t → ρ i = σ i) :
    t.eval N.pair ρ = t.eval N.pair σ := by
  induction t with
  | var i => exact h i (Nat.le_refl _)
  | par p => rfl
  | pair a b ha hb =>
    simp only [Term.eval]
    rw [ha (fun i hi => h i (Nat.le_trans hi (Nat.le_max_left _ _))),
      hb (fun i hi => h i (Nat.le_trans hi (Nat.le_max_right _ _)))]

theorem formula_agree (φ : Formula U) (ρ σ : Val U)
    (h : ∀ i, i ≤ ParamElim.formulaBound φ → ρ i = σ i) :
    φ.eval N.E N.pair ρ ↔ φ.eval N.E N.pair σ := by
  induction φ generalizing ρ σ with
  | eq a b | mem a b =>
    simp only [Formula.eval]
    rw [N.term_agree a ρ σ (fun i hi => h i (Nat.le_trans hi (Nat.le_max_left _ _))),
      N.term_agree b ρ σ (fun i hi => h i (Nat.le_trans hi (Nat.le_max_right _ _)))]
  | bot => rfl
  | and p r hp hr | or p r hp hr | imp p r hp hr | iff p r hp hr =>
    have ep := hp ρ σ (fun i hi => h i (Nat.le_trans hi (Nat.le_max_left _ _)))
    have er := hr ρ σ (fun i hi => h i (Nat.le_trans hi (Nat.le_max_right _ _)))
    first | exact and_congr ep er | exact or_congr ep er | exact imp_congr ep er | exact iff_congr ep er
  | not p hp => exact not_congr (hp ρ σ h)
  | all i p hp | ex i p hp =>
    have e (x : U) := hp (put ρ i x) (put σ i x) (fun j hj => by
      by_cases he : j = i <;> simp [put,he,h j (Nat.le_trans hj (Nat.le_max_right _ _))])
    first | exact forall_congr' e | exact exists_congr e

theorem lift_bound (φ : Sentence) : ParamElim.formulaBound (liftSentence (U := U) φ) = formulaMax φ := by
  have ht (t : Term Empty) : ParamElim.termBound (t.map (Empty.elim : Empty → U)) = termMax t := by
    induction t with
    | var => rfl
    | par e => exact e.elim
    | pair a b ha hb => simp [ParamElim.termBound,Term.map,termMax,ha,hb]
  induction φ <;> simp_all only [liftSentence,Formula.map,ParamElim.formulaBound,formulaMax,ht]

/-- Instantiate a finite list of universal quantifiers with the same valuation.
This preserves its value because put ρ i (ρ i) = ρ. -/
theorem unclose (names : List Nat) (φ : Sentence) (ρ : Val U)
    (h : (liftSentence (names.foldr (fun i ψ => Formula.all i ψ) φ)).eval N.E N.pair ρ) :
    (liftSentence φ).eval N.E N.pair ρ := by
  induction names with
  | nil => exact h
  | cons i names ih =>
    apply ih
    have he : put ρ i (ρ i) = ρ := by funext j; by_cases hj : j = i <;> simp [put,hj]
    have hh := h (ρ i)
    simpa only [he] using hh

theorem separation_of_sentence (a : U) (φ : Sentence) (ρ : Val U) :
    ∃ b, ∀ x, N.E x b ↔ N.E x a ∧ (liftSentence φ).eval N.E N.pair (put ρ 0 x) := by
  let i := formulaMax φ + 1
  let j := formulaMax φ + 2
  let body : Sentence := .all i (.ex j (.all 0 (.iff (.mem (v 0) (v j))
    (.and (.mem (v 0) (v i)) φ))))
  have h := N.unclose (List.range (formulaMax φ + 1)) body ρ
    (N.satisfies _ (.separation φ) ρ)
  change ∀ z, ∃ y, ∀ x, (liftSentence (.iff (.mem (v 0) (v j))
    (.and (.mem (v 0) (v i)) φ))).eval N.E N.pair (put (put (put ρ i z) j y) 0 x) at h
  obtain ⟨b,hb⟩ := h a
  refine ⟨b,fun x => ?_⟩
  have he := hb x
  have hi : i ≠ 0 := by dsimp [i]; omega
  have hj : j ≠ 0 := by dsimp [j]; omega
  have hij : i ≠ j := by dsimp [i,j]; omega
  have eqval : (liftSentence φ).eval N.E N.pair (put (put (put ρ i a) j b) 0 x) ↔
      (liftSentence φ).eval N.E N.pair (put ρ 0 x) := by
    apply N.formula_agree
    rw [lift_bound]
    intro k hk
    have hki : k ≠ i := by dsimp [i]; omega
    have hkj : k ≠ j := by dsimp [j]; omega
    by_cases hk0 : k = 0 <;> simp [put,hk0,hki,hkj]
  simpa [liftSentence,Formula.map,Term.map,Formula.eval,Term.eval,put,hi,hj,hij,eqval] using he

theorem separation (a : U) (φ : Formula U) (ρ : Val U) :
    ∃ b, ∀ x, N.E x b ↔ N.E x a ∧ φ.eval N.E N.pair (put ρ 0 x) := by
  obtain ⟨ψ,σ,h⟩ := ParamElim.eliminate_params φ ρ
  obtain ⟨b,hb⟩ := N.separation_of_sentence a ψ σ
  exact ⟨b,fun x => (hb x).trans (and_congr Iff.rfl (h N.E N.pair x))⟩

noncomputable def recovered : Recovered U where
  E := N.E
  empty := N.empty
  upair := N.upair
  union := N.union
  power := N.power
  ext := N.extensional
  mem_empty := N.mem_empty
  mem_upair := N.mem_upair
  mem_union := N.mem_union
  mem_power := N.mem_power
  separation := by
    intro a φ ρ
    simpa only [← N.pair_correct] using N.separation a φ ρ

theorem recovered_mem (x y : U) : N.recovered.E x y = N.E x y := rfl

theorem recovered_pair : N.recovered.pair = N.pair := by
  funext a b
  exact (N.pair_correct a b).symm

theorem foundation : InternalFoundation N.recovered := by
  apply (foundationSentence_adequate N.recovered (fun _ => N.point)).1
  change (foundationSentence : Formula U).eval N.E N.recovered.pair (fun _ => N.point)
  rw [recovered_pair]
  exact N.satisfies _ ZCLRAxiom.foundation (fun _ => N.point)

theorem lr (n : Nat) : (LRsentence n : Formula U).eval N.recovered.E N.recovered.pair
    (fun _ => N.recovered.empty) := by
  -- LRsentence is polymorphic in the type of parameters and contains none.
  have h := N.satisfies _ (.LR n) (fun _ => N.recovered.empty)
  have hg (i : Nat) : liftSentence (LimitRankSyntax.goodAt (A := Empty) i) =
      LimitRankSyntax.goodAt (A := U) i := rfl
  have hc (m i : Nat) : liftSentence (chainEndFormula (LimitRankSyntax.goodAt (A := Empty)) m i) =
      chainEndFormula (LimitRankSyntax.goodAt (A := U)) m i := by
    induction m generalizing i with
    | zero => exact hg i
    | succ m ih => simp only [chainEndFormula,liftSentence,Formula.map,Term.map,hg,ih]
  have hL : liftSentence (LRsentence (A := Empty) n) = LRsentence (A := U) n := by
    change Formula.ex 0 (liftSentence (chainEndFormula (LimitRankSyntax.goodAt (A := Empty)) n 0)) = _
    rw [hc]
    rfl
  rw [hL] at h
  change (LRsentence n : Formula U).eval N.E N.recovered.pair (fun _ => N.recovered.empty)
  rw [recovered_pair]
  exact h

theorem wellOrders : AllInternalWellOrders N.recovered := by
  have h := N.satisfies _ ZCLRAxiom.choice (fun _ => N.point)
  simp [choiceSentence,liftSentence,Formula.map,Term.map,Formula.eval,Term.eval,put] at h
  intro a
  obtain ⟨order,_,_,_,linear,least⟩ := h a
  refine ⟨order, ?_, ?_⟩
  · simpa only [Recovered.Edge,recovered_pair,recovered_mem] using linear
  · intro i hi h
    obtain ⟨x,hx⟩ := h
    simpa only [Recovered.Edge,recovered_pair,recovered_mem] using least i hi x hx

include N

/-- Source satisfaction now supplies the earlier semantic model interface.
    Still conditional on the metatheoretic filter, not a Con theorem. -/
theorem reconstructed_from_ZCLR_model
    (F : TruthFilter (List (Demand SkolemSymbol)))
    (tails : ∀ d, F.large (fun ds => d ∈ ds)) :
    ∃ (W : Type) (D : RankData W), LimitRankSyntax.Holds D.M D.rank ∧
      D.SatisfiesNFU ∧ D.SatisfiesETCS ∧
      ∃ I S, D.EndomorphismWitness I S ∧
        ∀ x y, D.In y → (D.M.E x y ↔ ∃ image,
          D.BEdge S (D.Bsingle y) image ∧ D.Bmem x image) :=
  reconstructed_model_from_Zermelo_LR N.recovered N.foundation N.lr N.wellOrders F tails

end SourceModel
end Holmes.ModelTheory.ZCSourceSyntax
