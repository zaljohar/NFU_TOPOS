import NFUTopos.Transfer
namespace NFUTopos
universe u v w

/-- The translated first-order formulas have type-indexed, ambient-definable
    carriers, pairing operations and sethood tests. No external automorphism
    occurs inside their evaluation language. -/
structure AmbientSignature (W : Type v) where
  mem : W → W → Prop
  carrier : Int → W → Prop
  setAt : Int → W → Prop
  pairAt : Int → W → W → W

inductive ATerm where
  | var : Nat → ATerm
  | pair : Int → ATerm → ATerm → ATerm

namespace ATerm
def eval {W : Type v} (A : AmbientSignature W) (v : Nat → W) : ATerm → W
  | .var i => v i
  | .pair k a b => A.pairAt k (eval A v a) (eval A v b)
end ATerm

inductive AFormula where
  | eq : ATerm → ATerm → AFormula
  | mem : ATerm → ATerm → AFormula
  | isSet : Int → ATerm → AFormula
  | bot : AFormula
  | imp : AFormula → AFormula → AFormula
  | conj : AFormula → AFormula → AFormula
  | all : Nat → Int → AFormula → AFormula

namespace AFormula
def eval {W : Type v} (A : AmbientSignature W) (v : Nat → W) : AFormula → Prop
  | .eq a b => a.eval A v = b.eval A v
  | .mem a b => A.mem (a.eval A v) (b.eval A v)
  | .isSet k a => A.setAt k (a.eval A v)
  | .bot => False
  | .imp p q => eval A v p → eval A v q
  | .conj p q => eval A v p ∧ eval A v q
  | .all i k p => ∀ x : W, A.carrier k x → eval A (update v i x) p
end AFormula

namespace Term
def translate (t : Nat → Int) : Term → ATerm
  | .var i => .var i
  | .pair a b => .pair (a.level t) (translate t a) (translate t b)
end Term

namespace Formula
def translate (t : Nat → Int) : Formula → AFormula
  | .eq a b => .eq (a.translate t) (b.translate t)
  | .mem a b => .conj (.mem (a.translate t) (b.translate t))
      (.isSet (b.level t) (b.translate t))
  | .isSet a => .isSet (a.level t) (a.translate t)
  | .bot => .bot
  | .imp p q => .imp (translate t p) (translate t q)
  | .all i p => .all i (t i) (translate t p)
end Formula

/-- Concrete intended instance: enc k x = j^(-k)(x), carrier k = V_{j^(-k)(alpha)},
    setAt k = V_{j^(-k)(delta+1)}, pairAt k uses j^(-k)(m).
    The last field is *ambient* separation for the displayed first-order syntax.
    Its derivation from actual ZFC Separation remains part of the source bridge. -/
structure ShiftData {U : Type u} (N : Signature U) (internal : (U → Prop) → Prop)
    (W : Type v) where
  ambient : AmbientSignature W
  enc : Int → U → W
  enc_inj : ∀ k a b, enc k a = enc k b → a = b
  in_carrier : ∀ k x, ambient.carrier k (enc k x)
  onto_carrier : ∀ k z, ambient.carrier k z → ∃ x, enc k x = z
  pair_law : ∀ k a b, ambient.pairAt k (enc k a) (enc k b) = enc k (N.pair a b)
  set_law : ∀ k a, N.isSet a ↔ ambient.setAt k (enc k a)
  mem_law : ∀ k a b, N.mem a b ↔
    ambient.mem (enc k a) (enc (k+1) b) ∧ ambient.setAt (k+1) (enc (k+1) b)
  separation : ∀ (p : AFormula) (v : Nat → W) (i : Nat) (k : Int),
    internal (fun x => p.eval ambient (update v i (enc k x)))

namespace ShiftData
variable {U : Type u} {W : Type v} {N : Signature U} {internal : (U → Prop) → Prop}
variable (S : ShiftData N internal W)

def encVal (t : Nat → Int) (v : Nat → U) : Nat → W := fun i => S.enc (t i) (v i)

theorem enc_update (t : Nat → Int) (v : Nat → U) (i : Nat) (x : U) :
    S.encVal t (update v i x) = update (S.encVal t v) i (S.enc (t i) x) := by
  funext k
  by_cases hk : k = i
  · subst k
    simp [encVal, update]
  · simp [encVal, update, hk]

theorem term_correct (t : Nat → Int) (v : Nat → U) (a : Term)
    (h : a.wellTyped t) :
    (a.translate t).eval S.ambient (S.encVal t v) = S.enc (a.level t) (a.eval N v) := by
  induction a with
  | var i => rfl
  | pair a b ia ib =>
    change S.ambient.pairAt (a.level t)
      ((a.translate t).eval S.ambient (S.encVal t v))
      ((b.translate t).eval S.ambient (S.encVal t v)) =
      S.enc (a.level t) (N.pair (a.eval N v) (b.eval N v))
    rw [ia h.1, ib h.2.1, ← h.2.2]
    exact S.pair_law _ _ _

theorem formula_correct (t : Nat → Int) (p : Formula) (v : Nat → U)
    (h : p.stratified t) :
    (p.translate t).eval S.ambient (S.encVal t v) ↔ p.eval N v := by
  induction p generalizing v with
  | eq a b =>
    change ((a.translate t).eval S.ambient (S.encVal t v) =
      (b.translate t).eval S.ambient (S.encVal t v)) ↔ a.eval N v = b.eval N v
    rw [S.term_correct t v a h.1, S.term_correct t v b h.2.1, ← h.2.2]
    exact ⟨S.enc_inj _ _ _, fun he => congrArg (S.enc (a.level t)) he⟩
  | mem a b =>
    change (S.ambient.mem ((a.translate t).eval S.ambient (S.encVal t v))
      ((b.translate t).eval S.ambient (S.encVal t v)) ∧
      S.ambient.setAt (b.level t) ((b.translate t).eval S.ambient (S.encVal t v))) ↔
      N.mem (a.eval N v) (b.eval N v)
    rw [S.term_correct t v a h.1, S.term_correct t v b h.2.1, h.2.2]
    exact (S.mem_law _ _ _).symm
  | isSet a =>
    change S.ambient.setAt (a.level t) ((a.translate t).eval S.ambient (S.encVal t v)) ↔
      N.isSet (a.eval N v)
    rw [S.term_correct t v a h]
    exact (S.set_law _ _).symm
  | bot => exact Iff.rfl
  | imp p q ip iq =>
    change ((p.translate t).eval S.ambient (S.encVal t v) →
      (q.translate t).eval S.ambient (S.encVal t v)) ↔ (p.eval N v → q.eval N v)
    constructor
    · intro hh hp
      exact (iq v h.2).1 (hh ((ip v h.1).2 hp))
    · intro hh hp
      exact (iq v h.2).2 (hh ((ip v h.1).1 hp))
  | all i p ih =>
    change (∀ z : W, S.ambient.carrier (t i) z →
      (p.translate t).eval S.ambient (update (S.encVal t v) i z)) ↔
      ∀ x : U, p.eval N (update v i x)
    constructor
    · intro hh x
      have he := hh (S.enc (t i) x) (S.in_carrier (t i) x)
      rw [← S.enc_update t v i x] at he
      exact (ih (update v i x) h).1 he
    · intro hh z hz
      obtain ⟨x, hx⟩ := S.onto_carrier (t i) z hz
      rw [← hx, ← S.enc_update t v i x]
      exact (ih (update v i x) h).2 (hh x)

include S in
theorem comprehension
    (represent : ∀ X : U → Prop, internal X ↔
      ∃ a, N.isSet a ∧ ∀ x, N.mem x a ↔ X x) : Comprehension N := by
  intro p t v i hp
  have hi := S.separation (p.translate t) (S.encVal t v) i (t i)
  obtain ⟨a, ha, hm⟩ := (represent _).1 hi
  refine ⟨a, ha, ?_⟩
  intro x
  have h := hm x
  rw [← S.enc_update t v i x] at h
  exact h.trans (S.formula_correct t p (update v i x) hp)

end ShiftData

namespace Presentation
variable {U : Type u} {I : Type v} {W : Type w}
variable {N : Signature U} {C : RankCut U I} (P : Presentation N C)

theorem full_axioms_from_shift (S : ShiftData N C.internal W)
    (hn : Nonempty U)
    (hs : ∀ x a, N.mem x a → N.isSet a)
    (he : ∀ a b, N.isSet a → N.isSet b → (∀ x, N.mem x a ↔ N.mem x b) → a = b) :
    P.expansion.Axioms := by
  apply P.extension_axioms
  exact ⟨hn, hs, he, P.pair_injective, S.comprehension P.represent,
    fun a b _ _ => P.all_pairs_empty a b⟩

end Presentation
end NFUTopos
