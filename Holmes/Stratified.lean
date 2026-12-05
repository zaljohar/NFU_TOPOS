import Holmes.Boffa

namespace Holmes

/-- A stratification assigns a type to each variable, including parameter
    variables. Bound names may be renamed before assigning types. -/
inductive Stratified (type : Nat → Nat) where
  | eq (i j : Nat) (same : type i = type j)
  | mem (i j : Nat) (next : type j = type i + 1)
  | set (i : Nat)
  | bot
  | imp (p q : Stratified type)
  | all (i : Nat) (p : Stratified type)

/-- The ordinary untyped NFU language in an implication/false/universal
    basis. Parameters are interpreted by valuations of free variables. -/
inductive NFUFormula where
  | eq (i j : Nat)
  | mem (i j : Nat)
  | set (i : Nat)
  | bot
  | imp (p q : NFUFormula)
  | all (i : Nat) (p : NFUFormula)

def Stratified.erase {type : Nat → Nat} : Stratified type → NFUFormula
  | .eq i j _ => .eq i j
  | .mem i j _ => .mem i j
  | .set i => .set i
  | .bot => .bot
  | .imp p q => .imp p.erase q.erase
  | .all i p => .all i p.erase

def NFUFormula.HasStratification (φ : NFUFormula) : Prop :=
  ∃ (type : Nat → Nat) (typed : Stratified type), typed.erase = φ

/-- A syntactic fragment of bounded set-theoretic formulas. Every
    quantifier has an explicit set parameter as its bound. -/
inductive Formula.ParameterBounded {U : Type u} : Formula U → Prop where
  | eq (i j : Nat) : ParameterBounded (.eq (v i) (v j))
  | memVars (i j : Nat) : ParameterBounded (.mem (v i) (v j))
  | memParam (i : Nat) (a : U) : ParameterBounded (.mem (v i) (k a))
  | bot : ParameterBounded .bot
  | and {p q} : ParameterBounded p → ParameterBounded q → ParameterBounded (.and p q)
  | imp {p q} : ParameterBounded p → ParameterBounded q → ParameterBounded (.imp p q)
  | all (i : Nat) (a : U) {p} : ParameterBounded p →
      ParameterBounded (.all i (.imp (.mem (v i) (k a)) p))

namespace RankData

universe u
variable {U : Type u} (D : RankData U)

def down (D : RankData U) : Nat → U → U
  | 0 => id
  | n + 1 => fun x => down D n (D.inv x)

theorem down_preserves (n : Nat) (x y : U) :
    D.M.E (D.down n x) (D.down n y) ↔ D.M.E x y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [down,ih]
    simpa only [D.right] using (D.preserve (D.inv x) (D.inv y)).symm

theorem down_eq (n : Nat) (x y : U) : D.down n x = D.down n y ↔ x = y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [down,ih]
    exact ⟨fun h => by simpa only [D.right] using congrArg D.j h, congrArg D.inv⟩

theorem down_surjective (n : Nat) (x : U) : ∃ y, D.down n y = x := by
  induction n with
  | zero => exact ⟨x,rfl⟩
  | succ n ih =>
    obtain ⟨y,hy⟩ := ih
    exact ⟨D.j y,by simpa only [down,D.left] using hy⟩

def encodeVal (type : Nat → Nat) (ρ : Val U) : Val U :=
  fun i => D.down (type i) (ρ i)

theorem encodeVal_put (type : Nat → Nat) (ρ : Val U) (i : Nat) (x : U) :
    D.encodeVal type (put ρ i x) = put (D.encodeVal type ρ) i (D.down (type i) x) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [encodeVal,put]
  · simp [encodeVal,put,h]

def stratEval (D : RankData U) {type : Nat → Nat} (ρ : Val U) : Stratified type → Prop
  | .eq i j _ => ρ i = ρ j
  | .mem i j _ => D.Bmem (ρ i) (ρ j)
  | .set i => D.BSet (ρ i)
  | .bot => False
  | .imp p q => stratEval D ρ p → stratEval D ρ q
  | .all i p => ∀ x, D.In x → stratEval D (put ρ i x) p

/-- Type shifts enter the ordinary formula only as set parameters. -/
def translate (D : RankData U) {type : Nat → Nat} : Stratified type → Formula U
  | .eq i j _ => .eq (v i) (v j)
  | .mem i j _ =>
    .and (.mem (v i) (v j)) (.mem (v j) (k (D.down (type j) (D.M.power D.lower))))
  | .set i => .mem (v i) (k (D.down (type i) (D.M.power D.lower)))
  | .bot => .bot
  | .imp p q => .imp (translate D p) (translate D q)
  | .all i p => .all i (.imp (.mem (v i) (k (D.down (type i) D.rank))) (translate D p))

theorem translate_bounded {type : Nat → Nat} (φ : Stratified type) :
    (D.translate φ).ParameterBounded := by
  induction φ with
  | eq i j _ => exact .eq i j
  | mem i j _ => exact .and (.memVars i j) (.memParam j _)
  | set i => exact .memParam i _
  | bot => exact .bot
  | imp p q hp hq => exact .imp hp hq
  | all i p hp => exact .all i _ hp

theorem translate_correct {type : Nat → Nat} (φ : Stratified type) (ρ : Val U) :
    (D.translate φ).eval D.M.E D.M.pair (D.encodeVal type ρ) ↔ D.stratEval ρ φ := by
  induction φ generalizing ρ with
  | eq i j same =>
    change (D.down (type i) (ρ i) = D.down (type j) (ρ j)) ↔ ρ i = ρ j
    rw [← same,D.down_eq]
  | mem i j next =>
    change (D.M.E (D.down (type i) (ρ i)) (D.down (type j) (ρ j)) ∧
      D.M.E (D.down (type j) (ρ j)) (D.down (type j) (D.M.power D.lower))) ↔
      D.Bmem (ρ i) (ρ j)
    have shift : D.down (type j) (D.j (ρ i)) = D.down (type i) (ρ i) := by
      simp only [next, down,D.left]
    rw [← shift,D.down_preserves,D.down_preserves,D.M.mem_power]
    rfl
  | set i =>
    change D.M.E (D.down (type i) (ρ i)) (D.down (type i) (D.M.power D.lower)) ↔ D.BSet (ρ i)
    rw [D.down_preserves,D.M.mem_power]
    rfl
  | bot => rfl
  | imp p q hp hq =>
    exact imp_congr (hp ρ) (hq ρ)
  | all i p ih =>
    change (∀ y, D.M.E (put (D.encodeVal type ρ) i y i) (D.down (type i) D.rank) →
      (D.translate p).eval D.M.E D.M.pair (put (D.encodeVal type ρ) i y)) ↔
      ∀ x, D.In x → stratEval D (put ρ i x) p
    have self (y : U) : put (D.encodeVal type ρ) i y i = y := by simp [put]
    simp only [self]
    constructor
    · intro h x hx
      apply (ih (put ρ i x)).1
      rw [D.encodeVal_put]
      exact h _ ((D.down_preserves _ _ _).2 hx)
    · intro h y hy
      obtain ⟨x,rfl⟩ := D.down_surjective (type i) y
      rw [← D.encodeVal_put]
      exact (ih (put ρ i x)).2 (h x ((D.down_preserves _ _ _).1 hy))

/-- Comprehension with arbitrary parameters and with variable zero reserved
    for the element under comprehension. All quantifiers range over the
    Boffa domain. The result lies in that domain and has sethood. -/
theorem stratified_comprehension_of_boundedSeparation
    (separate : ∀ (a : U) (ψ : Formula U) (ν : Val U), ψ.ParameterBounded →
      ∃ b, ∀ x, D.M.E x b ↔ D.M.E x a ∧ ψ.eval D.M.E D.M.pair (put ν 0 x))
    {type : Nat → Nat} (φ : Stratified type) (ρ : Val U) :
    ∃ a, D.In a ∧ D.BSet a ∧
      ∀ x, D.Bmem x a ↔ D.In x ∧ D.stratEval (put ρ 0 x) φ := by
  obtain ⟨s,hs⟩ := separate (D.down (type 0) D.rank)
    (D.translate φ) (D.encodeVal type ρ) (D.translate_bounded φ)
  obtain ⟨p,hp⟩ := D.down_surjective (type 0) s
  have spec (x : U) : D.M.E x p ↔ D.In x ∧ D.stratEval (put ρ 0 x) φ := by
    rw [← D.down_preserves (type 0) x p,hp,hs,D.down_preserves]
    change (D.In x ∧ (D.translate φ).eval D.M.E D.M.pair
      (put (D.encodeVal type ρ) 0 (D.down (type 0) x))) ↔ _
    rw [← D.encodeVal_put,D.translate_correct]
  have ha := D.rep_set (fun x hx => ((spec x).1 hx).1)
  exact ⟨D.j p,D.bset_in ha,ha,fun x =>
    (D.rep_mem (fun y hy => ((spec y).1 hy).1) x).trans (spec x)⟩

theorem stratified_comprehension {type : Nat → Nat} (φ : Stratified type) (ρ : Val U) :
    ∃ a, D.In a ∧ D.BSet a ∧
      ∀ x, D.Bmem x a ↔ D.In x ∧ D.stratEval (put ρ 0 x) φ :=
  D.stratified_comprehension_of_boundedSeparation
    (fun a ψ ν _ => D.M.separation a ψ ν) φ ρ

def nfuEval (D : RankData U) (ρ : Val U) : NFUFormula → Prop
  | .eq i j => ρ i = ρ j
  | .mem i j => D.Bmem (ρ i) (ρ j)
  | .set i => D.BSet (ρ i)
  | .bot => False
  | .imp p q => nfuEval D ρ p → nfuEval D ρ q
  | .all i p => ∀ x, D.In x → nfuEval D (put ρ i x) p

theorem eval_erase {type : Nat → Nat} (φ : Stratified type) (ρ : Val U) :
    D.nfuEval ρ φ.erase ↔ D.stratEval ρ φ := by
  induction φ generalizing ρ with
  | eq | mem | set | bot => rfl
  | imp p q hp hq => exact imp_congr (hp ρ) (hq ρ)
  | all i p ih =>
    change (∀ x, D.In x → D.nfuEval (put ρ i x) p.erase) ↔
      ∀ x, D.In x → D.stratEval (put ρ i x) p
    exact ⟨fun h x hx => (ih _).1 (h x hx), fun h x hx => (ih _).2 (h x hx)⟩

theorem nfu_comprehension (φ : NFUFormula) (hφ : φ.HasStratification) (ρ : Val U) :
    ∃ a, D.In a ∧ D.BSet a ∧
      ∀ x, D.Bmem x a ↔ D.In x ∧ D.nfuEval (put ρ 0 x) φ := by
  obtain ⟨type,typed,rfl⟩ := hφ
  obtain ⟨a,ha,hset,hspec⟩ := D.stratified_comprehension typed ρ
  exact ⟨a,ha,hset,fun x => (hspec x).trans (and_congr_right (fun _ => (D.eval_erase typed _).symm))⟩

/-- Extensionality is restricted to sets and compares members in the
    Boffa domain, as the first-order NFU axiom does. -/
theorem nfu_weak_extensionality {a b : U} (ha : D.BSet a) (hb : D.BSet b)
    (he : ∀ x, D.In x → (D.Bmem x a ↔ D.Bmem x b)) : a = b := by
  apply D.b_ext ha hb
  intro x
  exact ⟨fun h => (he x (D.bmem_in h)).1 h, fun h => (he x (D.bmem_in h)).2 h⟩

theorem nfu_membership_implies_sethood {x a : U} (h : D.Bmem x a) : D.BSet a := h.2

end RankData
end Holmes
