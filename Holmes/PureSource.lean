import Holmes.ClassicalTactics
import Holmes.SourceAdequacy

/-! A relational compiler into the actual equality/membership language.
We use the NFU logical syntax, but the source output contains no sethood
atoms. Pair terms are eliminated by their unique defining graph. This
file is new, uncompiled source, not an additional model assumption. -/
namespace Holmes.ModelTheory.ZCSourceSyntax
open Holmes
universe u
namespace Relational

abbrev F := NFUFormula

def neg (p : F) : F := .imp p .bot
def conj (p q : F) : F := neg (.imp p (neg q))
def disj (p q : F) : F := .imp (neg p) q
def iff (p q : F) : F := conj (.imp p q) (.imp q p)
def ex (i : Nat) (p : F) : F := neg (.all i (neg p))

def eval {U : Type u} (E : U → U → Prop) (Set : U → Prop) (ρ : Val U) : F → Prop
  | .eq i j => ρ i = ρ j
  | .mem i j => E (ρ i) (ρ j)
  | .set i => Set (ρ i)
  | .bot => False
  | .imp p q => eval E Set ρ p → eval E Set ρ q
  | .all i p => ∀ x, eval E Set (put ρ i x) p

variable {U : Type u} (E : U → U → Prop) (Set : U → Prop) (ρ : Val U)

@[simp] theorem eval_neg (p : F) : eval E Set ρ (neg p) ↔ ¬ eval E Set ρ p := Iff.rfl
@[simp] theorem eval_conj (p q : F) : eval E Set ρ (conj p q) ↔ eval E Set ρ p ∧ eval E Set ρ q := by
  classical
  simp only [conj,neg,eval]
  constructor
  · intro h
    by_cases hp : eval E Set ρ p
    · by_cases hq : eval E Set ρ q
      · exact ⟨hp,hq⟩
      · exact False.elim (h (fun _ => hq))
    · exact False.elim (h (fun hpp => False.elim (hp hpp)))
  · rintro ⟨hp,hq⟩ h
    exact h hp hq
@[simp] theorem eval_disj (p q : F) : eval E Set ρ (disj p q) ↔ eval E Set ρ p ∨ eval E Set ρ q := by
  classical
  simp only [disj,neg,eval]
  constructor
  · intro h
    by_cases hp : eval E Set ρ p
    · exact Or.inl hp
    · exact Or.inr (h hp)
  · intro h hp
    exact h.elim (fun a => False.elim (hp a)) id
@[simp] theorem eval_iff (p q : F) : eval E Set ρ (iff p q) ↔ (eval E Set ρ p ↔ eval E Set ρ q) := by
  rw [iff,eval_conj]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩
@[simp] theorem eval_ex (i : Nat) (p : F) : eval E Set ρ (ex i p) ↔ ∃ x, eval E Set (put ρ i x) p := by
  classical
  simp only [ex,neg,eval]
  constructor
  · intro h
    by_contra hn
    exact h (fun x hx => hn ⟨x,hx⟩)
  · rintro ⟨x,hx⟩ h
    exact h x hx

/-- These definitions use only relational atoms. All binder indices are
    chosen above the indices for the arguments. -/
def upairAt (a b p k : Nat) : F :=
  .all k (iff (.mem k p) (disj (.eq k a) (.eq k b)))
def pairAt (a b p k : Nat) : F :=
  ex k (ex (k+1) (conj (upairAt a a k (k+2))
    (conj (upairAt a b (k+1) (k+2)) (upairAt k (k+1) p (k+2)))))

theorem upairAt_eval (a b p k : Nat) (ha : a < k) (hb : b < k) (hp : p < k) :
    eval E Set ρ (upairAt a b p k) ↔ IsUPair E (ρ a) (ρ b) (ρ p) := by
  have hak : a ≠ k := by omega
  have hbk : b ≠ k := by omega
  have hpk : p ≠ k := by omega
  simp [upairAt,eval,IsUPair,put,hak,hbk,hpk]

theorem pairAt_eval (a b p k : Nat) (ha : a < k) (hb : b < k) (hp : p < k) :
    eval E Set ρ (pairAt a b p k) ↔ IsKuratowski E (ρ a) (ρ b) (ρ p) := by
  have hak : a ≠ k := by omega
  have hak' : a ≠ k+1 := by omega
  have hbk : b ≠ k := by omega
  have hbk' : b ≠ k+1 := by omega
  have hpk : p ≠ k := by omega
  have hpk' : p ≠ k+1 := by omega
  have hkk : k ≠ k+1 := by omega
  simp only [pairAt,eval_ex,eval_conj]
  simp (disch := omega) [upairAt_eval,IsKuratowski,put,hak,hak',hbk,hbk',hpk,hpk',hkk]

/-- A pure relational description of the value of a term. The recursive
    calls get a larger fresh-name supply; the output name is already live. -/
def termAt : Term Empty → Nat → Nat → F
  | .var i, out, _ => .eq out i
  | .par e, _, _ => nomatch e
  | .pair t s, out, k => ex k (ex (k+1)
      (conj (termAt t k (k+2)) (conj (termAt s (k+1) (k+2)) (pairAt k (k+1) out (k+2)))))

theorem term_eval_agree (q : U → U → U) (t : Term Empty) (σ τ : Val U)
    (h : ∀ i, i ≤ termMax t → σ i = τ i) :
    (t.map Empty.elim).eval q σ = (t.map Empty.elim).eval q τ := by
  induction t with
  | var i => exact h i (Nat.le_refl _)
  | par e => exact e.elim
  | pair a b ha hb =>
    simp only [Term.map,Term.eval]
    rw [ha (fun i hi => h i (Nat.le_trans hi (Nat.le_max_left _ _))),
        hb (fun i hi => h i (Nat.le_trans hi (Nat.le_max_right _ _)))]

variable (q : U → U → U)
variable (hq : ∀ a b p, IsKuratowski E a b p ↔ p = q a b)

include hq in
theorem termAt_eval (t : Term Empty) (out k : Nat)
    (ht : termMax t < k) (ho : out < k) :
    eval E Set ρ (termAt t out k) ↔ ρ out = (t.map Empty.elim).eval q ρ := by
  induction t generalizing ρ out k with
  | var i => rfl
  | par e => exact e.elim
  | pair t s ihT ihS =>
    have hT : termMax t < k := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) ht
    have hS : termMax s < k := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) ht
    simp only [termAt,eval_ex,eval_conj,Term.map,Term.eval]
    have aux (x y : U) :
        (eval E Set (put (put ρ k x) (k+1) y) (termAt t k (k+2)) ∧
          eval E Set (put (put ρ k x) (k+1) y) (termAt s (k+1) (k+2)) ∧
          eval E Set (put (put ρ k x) (k+1) y) (pairAt k (k+1) out (k+2))) ↔
        x = (t.map Empty.elim).eval q ρ ∧ y = (s.map Empty.elim).eval q ρ ∧ ρ out = q x y := by
      have et := ihT (put (put ρ k x) (k+1) y) k (k+2) (by omega) (by omega)
      have es := ihS (put (put ρ k x) (k+1) y) (k+1) (k+2) (by omega) (by omega)
      rw [et,es,pairAt_eval E Set _ _ _ _ _ (by omega) (by omega) (by omega),hq]
      have vt := term_eval_agree q t (put (put ρ k x) (k+1) y) ρ (fun i hi => by
        have h1 : i ≠ k := by omega
        have h2 : i ≠ k+1 := by omega
        simp [put,h1,h2])
      have vs := term_eval_agree q s (put (put ρ k x) (k+1) y) ρ (fun i hi => by
        have h1 : i ≠ k := by omega
        have h2 : i ≠ k+1 := by omega
        simp [put,h1,h2])
      rw [vt,vs]
      have h1 : out ≠ k := by omega
      have h2 : out ≠ k+1 := by omega
      have h3 : k ≠ k+1 := by omega
      simp [put,h1,h2,h3]
    constructor
    · rintro ⟨x,y,h⟩
      obtain ⟨hx,hy,hz⟩ := (aux x y).1 h
      simpa [hx,hy] using hz
    · intro h
      exact ⟨_,_,(aux _ _).2 ⟨rfl,rfl,h⟩⟩

/-- Preserve variable-only atomic formulas literally. Other atoms are
    relationalized by two fresh witnesses for the two term values. -/
def atom (rel : Nat → Nat → F) (t s : Term Empty) : F :=
  match t,s with
  | .var i,.var j => rel i j
  | _,_ =>
    let k := max (termMax t) (termMax s)+1
    ex k (ex (k+1) (conj (termAt t k (k+2)) (conj (termAt s (k+1) (k+2)) (rel k (k+1)))))

def compile : Sentence → F
  | .eq t s => atom .eq t s
  | .mem t s => atom .mem t s
  | .bot => .bot
  | .and p r => conj (compile p) (compile r)
  | .or p r => disj (compile p) (compile r)
  | .imp p r => .imp (compile p) (compile r)
  | .iff p r => iff (compile p) (compile r)
  | .not p => neg (compile p)
  | .ex i p => ex i (compile p)
  | .all i p => .all i (compile p)

include hq

/-- Prove the witness version separately from the variable-only optimization. -/
theorem witnessAtom_eval (t s : Term Empty) (rel : Nat → Nat → F) (P : U → U → Prop)
    (hrel : ∀ σ i j, eval E Set σ (rel i j) ↔ P (σ i) (σ j)) :
    let k := max (termMax t) (termMax s)+1
    eval E Set ρ (ex k (ex (k+1) (conj (termAt t k (k+2)) (conj (termAt s (k+1) (k+2)) (rel k (k+1)))))) ↔
      P ((t.map Empty.elim).eval q ρ) ((s.map Empty.elim).eval q ρ) := by
  dsimp only
  let k := max (termMax t) (termMax s)+1
  have ht : termMax t < k := by dsimp [k]; omega
  have hs : termMax s < k := by dsimp [k]; omega
  change eval E Set ρ (ex k (ex (k+1) (conj (termAt t k (k+2)) (conj (termAt s (k+1) (k+2)) (rel k (k+1)))))) ↔ _
  simp only [eval_ex,eval_conj]
  have aux (x y : U) : (eval E Set (put (put ρ k x) (k+1) y) (termAt t k (k+2)) ∧
    eval E Set (put (put ρ k x) (k+1) y) (termAt s (k+1) (k+2)) ∧
    eval E Set (put (put ρ k x) (k+1) y) (rel k (k+1))) ↔
    x = (t.map Empty.elim).eval q ρ ∧ y = (s.map Empty.elim).eval q ρ ∧ P x y := by
    rw [termAt_eval E Set _ q hq t k (k+2) (by omega) (by omega),
      termAt_eval E Set _ q hq s (k+1) (k+2) (by omega) (by omega),hrel]
    have et := term_eval_agree q t (put (put ρ k x) (k+1) y) ρ (fun i hi => by
      have h1 : i ≠ k := by omega
      have h2 : i ≠ k+1 := by omega
      simp [put,h1,h2])
    have es := term_eval_agree q s (put (put ρ k x) (k+1) y) ρ (fun i hi => by
      have h1 : i ≠ k := by omega
      have h2 : i ≠ k+1 := by omega
      simp [put,h1,h2])
    rw [et,es]
    have hkk : k ≠ k+1 := by omega
    simp [put,hkk]
  constructor
  · rintro ⟨x,y,h⟩
    obtain ⟨rfl,rfl,hp⟩ := (aux x y).1 h
    exact hp
  · intro h
    exact ⟨_,_,(aux _ _).2 ⟨rfl,rfl,h⟩⟩

theorem atom_eval (t s : Term Empty) (rel : Nat → Nat → F) (P : U → U → Prop)
    (hrel : ∀ σ i j, eval E Set σ (rel i j) ↔ P (σ i) (σ j)) :
    eval E Set ρ (atom rel t s) ↔ P ((t.map Empty.elim).eval q ρ) ((s.map Empty.elim).eval q ρ) := by
  cases t with
  | par e => exact e.elim
  | var i =>
    cases s with
    | par e => exact e.elim
    | var j => exact hrel ρ i j
    | pair a b => exact witnessAtom_eval E Set ρ q hq (.var i) (.pair a b) rel P hrel
  | pair a b =>
    cases s with
    | par e => exact e.elim
    | var j => exact witnessAtom_eval E Set ρ q hq (.pair a b) (.var j) rel P hrel
    | pair c d => exact witnessAtom_eval E Set ρ q hq (.pair a b) (.pair c d) rel P hrel

theorem compile_eval (φ : Sentence) : eval E Set ρ (compile φ) ↔ (liftSentence φ).eval E q ρ := by
  induction φ generalizing ρ with
  | eq t s => exact atom_eval E Set ρ q hq t s .eq Eq (fun _ _ _ => Iff.rfl)
  | mem t s => exact atom_eval E Set ρ q hq t s .mem E (fun _ _ _ => Iff.rfl)
  | bot => rfl
  | and p r hp hr => exact (eval_conj E Set ρ _ _).trans (and_congr (hp ρ) (hr ρ))
  | or p r hp hr => exact (eval_disj E Set ρ _ _).trans (or_congr (hp ρ) (hr ρ))
  | imp p r hp hr => exact imp_congr (hp ρ) (hr ρ)
  | iff p r hp hr => exact (eval_iff E Set ρ _ _).trans (iff_congr (hp ρ) (hr ρ))
  | not p hp => exact not_congr (hp ρ)
  | ex i p hp => exact (eval_ex E Set ρ _ _).trans (exists_congr (fun x => hp (put ρ i x)))
  | all i p hp => exact forall_congr' (fun x => hp (put ρ i x))

omit hq

/-- Source fragment has only equality and membership. In particular no
    sethood predicate or pair function is used by the compiled axioms. -/
inductive Pure : F → Prop where
  | eq i j : Pure (.eq i j)
  | mem i j : Pure (.mem i j)
  | bot : Pure .bot
  | imp {p r} : Pure p → Pure r → Pure (.imp p r)
  | all i {p} : Pure p → Pure (.all i p)

theorem pure_neg {p : F} (h : Pure p) : Pure (neg p) := .imp h .bot
theorem pure_conj {p r : F} (h : Pure p) (h' : Pure r) : Pure (conj p r) := pure_neg (.imp h (pure_neg h'))
theorem pure_disj {p r : F} (h : Pure p) (h' : Pure r) : Pure (disj p r) := .imp (pure_neg h) h'
theorem pure_iff {p r : F} (h : Pure p) (h' : Pure r) : Pure (iff p r) := pure_conj (.imp h h') (.imp h' h)
theorem pure_ex (i : Nat) {p : F} (h : Pure p) : Pure (ex i p) := pure_neg (.all i (pure_neg h))
theorem pure_upair (a b p k : Nat) : Pure (upairAt a b p k) := .all k (pure_iff (.mem _ _) (pure_disj (.eq _ _) (.eq _ _)))
theorem pure_pair (a b p k : Nat) : Pure (pairAt a b p k) := pure_ex _ (pure_ex _ (pure_conj (pure_upair _ _ _ _) (pure_conj (pure_upair _ _ _ _) (pure_upair _ _ _ _))))
theorem pure_term (t : Term Empty) (out k : Nat) : Pure (termAt t out k) := by
  induction t generalizing out k with
  | var i => exact .eq _ _
  | par e => exact e.elim
  | pair t s ht hs => exact pure_ex _ (pure_ex _ (pure_conj (ht _ _) (pure_conj (hs _ _) (pure_pair _ _ _ _))))
theorem pure_atom (rel : Nat → Nat → F) (h : ∀ i j, Pure (rel i j)) (t s : Term Empty) : Pure (atom rel t s) := by
  cases t <;> cases s <;> first | contradiction | exact h _ _ | exact pure_ex _ (pure_ex _ (pure_conj (pure_term _ _ _) (pure_conj (pure_term _ _ _) (h _ _))))
theorem compile_pure (φ : Sentence) : Pure (compile φ) := by
  induction φ with
  | eq t s => exact pure_atom .eq (fun _ _ => .eq _ _) t s
  | mem t s => exact pure_atom .mem (fun _ _ => .mem _ _) t s
  | bot => exact .bot
  | and p r hp hr => exact pure_conj hp hr
  | or p r hp hr => exact pure_disj hp hr
  | imp p r hp hr => exact .imp hp hr
  | iff p r hp hr => exact pure_iff hp hr
  | not p hp => exact pure_neg hp
  | ex i p hp => exact pure_ex i hp
  | all i p hp => exact .all i hp

/-- This is the actual pure membership source axiom family (no Rank). -/
def PureZCLR (p : F) : Prop := ∃ φ, ZCLRAxiom φ ∧ compile φ = p

theorem pureZCLR_pure {p : F} (h : PureZCLR p) : Pure p := by
  obtain ⟨φ,_,rfl⟩ := h
  exact compile_pure φ

structure PureModel (U : Type u) where
  point : U
  E : U → U → Prop
  satisfies : ∀ p, PureZCLR p → ∀ ρ, eval E (fun _ => True) ρ p

namespace PureModel
variable (N : PureModel U)

theorem extensional {a b : U} (h : ∀ x, N.E x a ↔ N.E x b) : a = b := by
  have he := N.satisfies _ ⟨extSentence,.ext,rfl⟩ (fun _ => N.point)
  simp [extSentence,compile,atom,eval,put] at he
  exact he a b h

theorem upair_exists (a b : U) : ∃ p, IsUPair N.E a b p := by
  have h := N.satisfies _ ⟨pairSentence,.pair,rfl⟩ (fun _ => N.point)
  simp [pairSentence,compile,atom,eval,put] at h
  exact h a b

noncomputable def upair (a b : U) : U := Classical.choose (N.upair_exists a b)
noncomputable def pair (a b : U) : U := N.upair (N.upair a a) (N.upair a b)
theorem upair_spec (a b : U) : IsUPair N.E a b (N.upair a b) := Classical.choose_spec (N.upair_exists a b)
theorem pair_spec (a b p : U) : IsKuratowski N.E a b p ↔ p = N.pair a b := by
  constructor
  · rintro ⟨s,t,hs,ht,hp⟩
    have es : s = N.upair a a := N.extensional (fun x => (hs x).trans ((N.upair_spec a a) x).symm)
    have et : t = N.upair a b := N.extensional (fun x => (ht x).trans ((N.upair_spec a b) x).symm)
    subst s; subst t
    exact N.extensional (fun x => (hp x).trans ((N.upair_spec _ _) x).symm)
  · rintro rfl
    exact ⟨_,_,N.upair_spec _ _,N.upair_spec _ _,N.upair_spec _ _⟩

/-- No external choice of a non-Kuratowski interpretation is involved. -/
noncomputable def toSourceModel : SourceModel U where
  point := N.point
  E := N.E
  pair := N.pair
  pair_def := fun a b => (N.pair_spec a b _).2 rfl
  satisfies := fun φ h ρ => (compile_eval N.E (fun _ => True) ρ N.pair N.pair_spec φ).1
    (N.satisfies _ ⟨φ,h,rfl⟩ ρ)

include N

/-- The source-model portion of the reduction now starts from a model of
    the pure relational source theory, not the Recovered interface. -/
theorem reconstructed_from_pure_ZCLR_model
    (Flt : TruthFilter (List (Demand SkolemSymbol)))
    (tails : ∀ d, Flt.large (fun ds => d ∈ ds)) :
    ∃ (W : Type) (D : RankData W), LimitRankSyntax.Holds D.M D.rank ∧
      D.SatisfiesNFU ∧ D.SatisfiesETCS ∧
      ∃ I S, D.EndomorphismWitness I S ∧
        ∀ x y, D.In y → (D.M.E x y ↔ ∃ image,
          D.BEdge S (D.Bsingle y) image ∧ D.Bmem x image) :=
  N.toSourceModel.reconstructed_from_ZCLR_model Flt tails

end PureModel
end Relational
end Holmes.ModelTheory.ZCSourceSyntax
