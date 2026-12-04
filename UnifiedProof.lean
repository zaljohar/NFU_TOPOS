import Std
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Tactic.DeriveEncodable
import Mathlib.Tactic.Tauto
import Lean
import Mathlib.Data.Nat.Pairing

section

/- NFUTopos/Specification.lean -/
/- Frozen object-language specification. The extra relation F is NOT in Formula.
   Named binders use ordinary shadowing. As usual stratified formulas can first
   be alpha-renamed so that different binders have different variable names. -/
namespace NFUTopos
universe u

structure Signature (U : Type u) where
  mem : U → U → Prop
  isSet : U → Prop
  pair : U → U → U

def update {U : Type u} (v : Nat → U) (i : Nat) (x : U) : Nat → U :=
  fun k => if k = i then x else v k

inductive Term where
  | var : Nat → Term
  | pair : Term → Term → Term
  deriving DecidableEq

namespace Term

def eval {U : Type u} (N : Signature U) (v : Nat → U) : Term → U
  | .var i => v i
  | .pair a b => N.pair (eval N v a) (eval N v b)

def level (t : Nat → Int) : Term → Int
  | .var i => t i
  | .pair a _ => level t a

def wellTyped (t : Nat → Int) : Term → Prop
  | .var _ => True
  | .pair a b => wellTyped t a ∧ wellTyped t b ∧ level t a = level t b

end Term

inductive Formula where
  | eq : Term → Term → Formula
  | mem : Term → Term → Formula
  | isSet : Term → Formula
  | bot : Formula
  | imp : Formula → Formula → Formula
  | all : Nat → Formula → Formula
  deriving DecidableEq

namespace Formula

def eval {U : Type u} (N : Signature U) (v : Nat → U) : Formula → Prop
  | .eq a b => a.eval N v = b.eval N v
  | .mem a b => N.mem (a.eval N v) (b.eval N v)
  | .isSet a => N.isSet (a.eval N v)
  | .bot => False
  | .imp p q => eval N v p → eval N v q
  | .all i p => ∀ x : U, eval N (update v i x) p

def stratified (t : Nat → Int) : Formula → Prop
  | .eq a b => a.wellTyped t ∧ b.wellTyped t ∧ a.level t = b.level t
  | .mem a b => a.wellTyped t ∧ b.wellTyped t ∧ b.level t = a.level t + 1
  | .isSet a => a.wellTyped t
  | .bot => True
  | .imp p q => stratified t p ∧ stratified t q
  | .all _ p => stratified t p

end Formula

def Empty {U : Type u} (N : Signature U) (a : U) : Prop :=
  ∀ x, ¬ N.mem x a

def Subset {U : Type u} (N : Signature U) (a b : U) : Prop :=
  N.isSet a ∧ ∀ x, N.mem x a → N.mem x b

def Comprehension {U : Type u} (N : Signature U) : Prop :=
  ∀ (p : Formula) (t : Nat → Int) (v : Nat → U) (i : Nat),
    p.stratified t → ∃ a, N.isSet a ∧ ∀ x, N.mem x a ↔ p.eval N (update v i x)

structure NFUAxioms {U : Type u} (N : Signature U) : Prop where
  nonempty : Nonempty U
  sethood : ∀ x a, N.mem x a → N.isSet a
  extensionality : ∀ a b, N.isSet a → N.isSet b →
    (∀ x, N.mem x a ↔ N.mem x b) → a = b
  pair_injective : ∀ a b c d, N.pair a b = N.pair c d → a = c ∧ b = d
  comprehension : Comprehension N
  empty_pair : ∀ a b, Empty N a → Empty N b → Empty N (N.pair a b)

structure Expansion (U : Type u) extends Signature U where
  F : U → U → Prop

namespace Expansion
variable {U : Type u} (N : Expansion U)

def domain (x : U) : Prop := ∃ y, N.F x y

def object (A : U) : Prop := N.isSet A ∧ ∀ x, N.mem x A → N.domain x

def F1 : Prop := ∀ a b c d, N.F a b → N.F c d → (a = c ↔ b = d)
def F2 : Prop := ∀ x y, N.F x y → Empty N.toSignature y
def F3 : Prop := ∀ x, N.isSet x → N.domain x
def F4 : Prop := ∀ a b c d, N.F a b → N.F c d → N.domain (N.pair b d)

def LF : Prop := ∀ A, N.object A → ∃ g, N.isSet g ∧ ∀ z,
  N.mem z g ↔ ∃ x y, N.mem x A ∧ N.F x y ∧ z = N.pair x y

def represents (A R e S : U) : Prop :=
  ∀ a, N.mem a A → (N.mem a S ↔ N.mem (N.pair e a) R)

def PR : Prop := ∀ A, N.object A → ∃ E R, N.object E ∧ N.isSet R ∧
  (∀ z, N.mem z R → ∃ e a, N.mem e E ∧ N.mem a A ∧ z = N.pair e a) ∧
  ∀ S, Subset N.toSignature S A → ∃ e, N.mem e E ∧ N.represents A R e S ∧
    ∀ e', N.mem e' E → N.represents A R e' S → e' = e

/-- Coded products are required to be exact, with no nonpair members. -/
def product (A B P : U) : Prop := N.isSet P ∧ ∀ z,
  N.mem z P ↔ ∃ a b u v, N.mem a A ∧ N.mem b B ∧
    N.F a u ∧ N.F b v ∧ z = N.pair u v

def products : Prop := ∀ A B, N.object A → N.object B → ∃ P, N.product A B P

def setOfSets (A : U) : Prop := N.isSet A ∧ ∀ x, N.mem x A → N.isSet x

def ordinaryGraph (A B g : U) : Prop := N.isSet g ∧
  (∀ z, N.mem z g → ∃ a b, N.mem a A ∧ N.mem b B ∧ z = N.pair a b) ∧
  ∀ a, N.mem a A → ∃ b, N.mem b B ∧ N.mem (N.pair a b) g ∧
    ∀ b', N.mem b' B → N.mem (N.pair a b') g → b' = b

def edge (g a b : U) : Prop := ∃ u v, N.F a u ∧ N.F b v ∧ N.mem (N.pair u v) g

def morphism (A B g : U) : Prop := N.object A ∧ N.object B ∧ N.isSet g ∧
  (∀ z, N.mem z g → ∃ a b u v, N.mem a A ∧ N.mem b B ∧
    N.F a u ∧ N.F b v ∧ z = N.pair u v) ∧
  ∀ a, N.mem a A → ∃ b, N.mem b B ∧ N.edge g a b ∧
    ∀ b', N.mem b' B → N.edge g a b' → b' = b

structure Axioms : Prop where
  base : NFUAxioms N.toSignature
  f1 : N.F1
  f2 : N.F2
  f3 : N.F3
  f4 : N.F4
  lf : N.LF
  pr : N.PR

end Expansion
end NFUTopos

end

section

/- NFUTopos/Binding.lean -/
namespace NFUTopos
universe u

namespace Term

def rename (f : Nat → Nat) : Term → Term
  | .var i => .var (f i)
  | .pair a b => .pair (a.rename f) (b.rename f)

theorem eval_rename {U : Type u} (N : Signature U) (v : Nat → U)
    (f : Nat → Nat) (t : Term) :
    (t.rename f).eval N v = t.eval N (v ∘ f) := by
  induction t with
  | var i => rfl
  | pair a b ha hb => simp [rename, eval, ha, hb]

end Term

namespace Formula

def binders : Formula → List Nat
  | .all i p => i :: p.binders
  | .imp p q => p.binders ++ q.binders
  | _ => []

/-- The renaming environment maps occurrences according to their current scope.
    Free names initially use even indices. Each binder gets a fresh odd index. -/
def freshen (f : Nat → Nat) (n : Nat) : Formula → Formula
  | .eq a b => .eq (a.rename f) (b.rename f)
  | .mem a b => .mem (a.rename f) (b.rename f)
  | .isSet a => .isSet (a.rename f)
  | .bot => .bot
  | .imp p q => .imp (p.freshen f n) (q.freshen f (n + p.binders.length))
  | .all i p => .all (2*n+1) (p.freshen (update f i (2*n+1)) (n+1))

theorem freshen_binders (p : Formula) (f : Nat → Nat) (n : Nat) :
    (p.freshen f n).binders = List.range' (2*n+1) p.binders.length 2 := by
  induction p generalizing f n with
  | eq | mem | isSet | bot => rfl
  | imp p q hp hq =>
    simp only [freshen, binders, List.length_append, hp, hq]
    rw [show 2*(n+p.binders.length)+1 = 2*n+1+2*p.binders.length by omega,
      List.range'_append]
  | all i p hp =>
    simp only [freshen, binders, List.length_cons, List.range'_succ, hp]
    congr 2

theorem eval_freshen {U : Type u} (N : Signature U) (p : Formula)
    (v : Nat → U) (f : Nat → Nat) (n : Nat)
    (hf : ∀ i k, n ≤ k → f i ≠ 2*k+1) :
    (p.freshen f n).eval N v ↔ p.eval N (v ∘ f) := by
  induction p generalizing v f n with
  | eq a b => simp [freshen, eval, Term.eval_rename]
  | mem a b => simp [freshen, eval, Term.eval_rename]
  | isSet a => simp [freshen, eval, Term.eval_rename]
  | bot => rfl
  | imp p q hp hq =>
    simp only [freshen, eval, hp v f n hf,
      hq v f (n+p.binders.length) (fun i k hk => hf i k (by omega))]
  | all i p hp =>
    have hnext (j k : Nat) (hk : n+1 ≤ k) :
        update f i (2*n+1) j ≠ 2*k+1 := by
      by_cases hj : j = i
      · simp only [update, hj, ite_true]
        omega
      · simpa [update, hj] using hf j k (by omega)
    have hval (x : U) :
        update v (2*n+1) x ∘ update f i (2*n+1) = update (v ∘ f) i x := by
      funext j
      by_cases hj : j = i
      · simp [update, hj]
      · simp [update, hj, hf j n (Nat.le_refl n)]
    simp only [freshen, eval, hp _ _ _ hnext, hval]

/-- Simultaneous alpha-renaming, including when a quantifier shadows a name
    that was free or bound at another occurrence. -/
theorem freshen_even {U : Type u} (N : Signature U) (p : Formula) (v : Nat → U) :
    let q := p.freshen (fun i => 2*i) 0
    q.binders.Nodup ∧ (q.eval N v ↔ p.eval N (fun i => v (2*i))) := by
  dsimp only
  constructor
  · rw [freshen_binders]
    exact List.nodup_range' 2
  · exact eval_freshen N p v _ _ (fun i k _ => by omega)

end Formula
end NFUTopos

end

section

/- NFUTopos/RankCut.lean -/
namespace NFUTopos
universe u v

/-- Abstract overspill interface. In the intended model I is omega^M and
    std n is the numeral of the external natural number n. Overspill here
    is an explicit hypothesis, not a theorem of ZFC formalized in this file. -/
structure RankCut (U : Type u) (I : Type v) where
  internal : (U → Prop) → Prop
  std : Nat → I
  le : I → I → Prop
  stage : I → U → Prop
  mono : ∀ i j, le i j → ∀ x, stage i x → stage j x
  overspill : ∀ X : U → Prop, internal X →
    (∀ n : Nat, ∃ x, X x ∧ ¬ stage (std n) x) →
    ∃ k, (∀ n : Nat, le (std n) k) ∧ ∃ x, X x ∧ ¬ stage k x

namespace RankCut
variable {U : Type u} {I : Type v} (C : RankCut U I)

def domain (x : U) : Prop := ∃ n : Nat, C.stage (C.std n) x

def Bounded (X : U → Prop) : Prop := ∃ n : Nat, ∀ x, X x → C.stage (C.std n) x

theorem bounded_of_internal (X : U → Prop) (hX : C.internal X)
    (hD : ∀ x, X x → C.domain x) : C.Bounded X := by
  classical
  apply Classical.byContradiction
  intro h
  have hbad : ∀ n : Nat, ∃ x, X x ∧ ¬ C.stage (C.std n) x := by
    intro n
    apply Classical.byContradiction
    intro hn
    apply h
    refine ⟨n, ?_⟩
    intro x hx
    apply Classical.byContradiction
    intro hs
    exact hn ⟨x, hx, hs⟩
  obtain ⟨k, hk, x, hx, hnot⟩ := C.overspill X hX hbad
  obtain ⟨n, hn⟩ := hD x hx
  exact hnot (C.mono (C.std n) k (hk n) x hn)

theorem domain_not_internal
    (hstrict : ∀ n : Nat, ∃ x, C.domain x ∧ ¬ C.stage (C.std n) x) :
    ¬ C.internal C.domain := by
  intro h
  obtain ⟨n, hn⟩ := C.bounded_of_internal C.domain h (fun _ hx => hx)
  obtain ⟨x, hx, hnot⟩ := hstrict n
  exact hnot (hn x hx)

end RankCut
end NFUTopos

end

section

/- NFUTopos/Transfer.lean -/
namespace NFUTopos
universe u v

/-- Internal sets below alpha are represented by NFU sets. The ambient
    membership relation in this interface is ordinary M-membership on V_alpha.
    Rank bounds, replacement and powerset fields must ultimately be discharged
    by an actual ZFC model, not postulated at the final endpoint. -/
structure Presentation {U : Type u} {I : Type v} (N : Signature U) (C : RankCut U I) where
  represent : ∀ X : U → Prop, C.internal X ↔
    ∃ a, N.isSet a ∧ ∀ x, N.mem x a ↔ X x
  set_in_domain : ∀ x, N.isSet x → C.domain x
  all_pairs_empty : ∀ x y, Empty N (N.pair x y)
  pair_injective : ∀ a b c d, N.pair a b = N.pair c d → a = c ∧ b = d
  code : U → U
  code_injective : ∀ x y, code x = code y → x = y
  code_empty : ∀ x, Empty N (code x)
  code_closed : ∀ x, C.domain x → C.domain (code x)
  pair_closed : ∀ x y, C.domain x → C.domain y → C.domain (N.pair x y)
  graph_internal : ∀ X : U → Prop, C.internal X →
    C.internal (fun z => ∃ x, X x ∧ z = N.pair x (code x))
  coded_product_internal : ∀ X Y : U → Prop, C.internal X → C.internal Y →
    C.internal (fun z => ∃ x y, X x ∧ Y y ∧ z = N.pair (code x) (code y))
  ambientMem : U → U → Prop
  ambient_ext : ∀ e f, (∀ a, ambientMem a e ↔ ambientMem a f) → e = f
  ambient_represent : ∀ X : U → Prop, C.internal X → C.Bounded X →
    ∃ e, ∀ a, ambientMem a e ↔ X a
  power_internal : ∀ X : U → Prop, C.internal X → C.Bounded X →
    C.internal (fun e => ∀ a, ambientMem a e → X a)
  power_bounded : ∀ X : U → Prop, C.Bounded X →
    C.Bounded (fun e => ∀ a, ambientMem a e → X a)
  incidence_internal : ∀ X Y : U → Prop, C.internal X → C.internal Y →
    C.internal (fun z => ∃ e a, Y e ∧ X a ∧ ambientMem a e ∧ z = N.pair e a)

namespace Presentation
variable {U : Type u} {I : Type v} {N : Signature U} {C : RankCut U I}
variable (P : Presentation N C)

def expansion : Expansion U :=
  { toSignature := N, F := fun x y => C.domain x ∧ y = P.code x }

@[simp] theorem domain_iff (x : U) : P.expansion.domain x ↔ C.domain x := by
  constructor
  · intro h
    obtain ⟨y, hy, _⟩ := h
    exact hy
  · intro h
    exact ⟨P.code x, h, rfl⟩

theorem f1 : P.expansion.F1 := by
  intro a b c d hab hcd
  change C.domain a ∧ b = P.code a at hab
  change C.domain c ∧ d = P.code c at hcd
  constructor
  · intro h
    rw [hab.2, hcd.2, h]
  · intro h
    apply P.code_injective
    exact hab.2.symm.trans (h.trans hcd.2)

theorem f2 : P.expansion.F2 := by
  intro x y h
  change C.domain x ∧ y = P.code x at h
  rw [h.2]
  exact P.code_empty x

theorem f3 : P.expansion.F3 := by
  intro x hx
  exact (P.domain_iff x).2 (P.set_in_domain x hx)

theorem f4 : P.expansion.F4 := by
  intro a b c d hab hcd
  change C.domain a ∧ b = P.code a at hab
  change C.domain c ∧ d = P.code c at hcd
  apply (P.domain_iff _).2
  rw [hab.2, hcd.2]
  exact P.pair_closed _ _ (P.code_closed _ hab.1) (P.code_closed _ hcd.1)

include P in
theorem extension_internal (a : U) (ha : N.isSet a) :
    C.internal (fun x => N.mem x a) :=
  (P.represent _).2 ⟨a, ha, fun _ => Iff.rfl⟩

theorem object_members (a : U) (ha : P.expansion.object a) :
    ∀ x, N.mem x a → C.domain x := by
  intro x hx
  exact (P.domain_iff x).1 (ha.2 x hx)

theorem lf : P.expansion.LF := by
  intro A hA
  have hX := P.extension_internal A hA.1
  obtain ⟨g, hg, hgraph⟩ := (P.represent _).1 (P.graph_internal _ hX)
  refine ⟨g, hg, ?_⟩
  intro z
  constructor
  · intro hz
    obtain ⟨x, hx, heq⟩ := (hgraph z).1 hz
    exact ⟨x, P.code x, hx, ⟨P.object_members A hA x hx, rfl⟩, heq⟩
  · intro hz
    obtain ⟨x, y, hx, hxy, heq⟩ := hz
    change C.domain x ∧ y = P.code x at hxy
    apply (hgraph z).2
    exact ⟨x, hx, heq.trans (congrArg (N.pair x) hxy.2)⟩

theorem products : P.expansion.products := by
  intro A B hA hB
  have hX := P.extension_internal A hA.1
  have hY := P.extension_internal B hB.1
  obtain ⟨g, hg, hgraph⟩ := (P.represent _).1 (P.coded_product_internal _ _ hX hY)
  refine ⟨g, hg, ?_⟩
  intro z
  constructor
  · intro hz
    obtain ⟨a, b, ha, hb, heq⟩ := (hgraph z).1 hz
    exact ⟨a, b, P.code a, P.code b, ha, hb,
      ⟨P.object_members A hA a ha, rfl⟩,
      ⟨P.object_members B hB b hb, rfl⟩, heq⟩
  · intro hz
    obtain ⟨a, b, u, v, ha, hb, hu, hv, heq⟩ := hz
    change C.domain a ∧ u = P.code a at hu
    change C.domain b ∧ v = P.code b at hv
    apply (hgraph z).2
    refine ⟨a, b, ha, hb, ?_⟩
    exact heq.trans ((congrArg (fun w => N.pair w v) hu.2).trans
      (congrArg (N.pair (P.code a)) hv.2))

theorem pr : P.expansion.PR := by
  intro A hA
  let X : U → Prop := fun a => N.mem a A
  let Y : U → Prop := fun e => ∀ a, P.ambientMem a e → X a
  have hX : C.internal X := P.extension_internal A hA.1
  have hXD : ∀ a, X a → C.domain a := P.object_members A hA
  have hXB := C.bounded_of_internal X hX hXD
  have hY : C.internal Y := P.power_internal X hX hXB
  obtain ⟨n, hn⟩ := P.power_bounded X hXB
  have hYD : ∀ e, Y e → C.domain e := fun e he => ⟨n, hn e he⟩
  obtain ⟨E, hE, hEmem⟩ := (P.represent Y).1 hY
  obtain ⟨R, hR, hRmem⟩ := (P.represent _).1 (P.incidence_internal X Y hX hY)
  have hobj : P.expansion.object E := by
    refine ⟨hE, ?_⟩
    intro e he
    exact (P.domain_iff e).2 (hYD e ((hEmem e).1 he))
  have hinc : ∀ e a, N.mem (N.pair e a) R ↔ Y e ∧ X a ∧ P.ambientMem a e := by
    intro e a
    constructor
    · intro h
      obtain ⟨e', a', he, ha, hm, hp⟩ := (hRmem _).1 h
      obtain ⟨heq, haq⟩ := P.pair_injective e a e' a' hp
      subst e'
      subst a'
      exact ⟨he, ha, hm⟩
    · intro h
      exact (hRmem _).2 ⟨e, a, h.1, h.2.1, h.2.2, rfl⟩
  refine ⟨E, R, hobj, hR, ?_, ?_⟩
  · intro z hz
    obtain ⟨e, a, he, ha, _, hp⟩ := (hRmem z).1 hz
    exact ⟨e, a, (hEmem e).2 he, ha, hp⟩
  · intro S hS
    have hSint := P.extension_internal S hS.1
    have hSD : ∀ a, N.mem a S → C.domain a := fun a ha => hXD a (hS.2 a ha)
    have hSB := C.bounded_of_internal _ hSint hSD
    obtain ⟨e, he⟩ := P.ambient_represent _ hSint hSB
    have heY : Y e := fun a ha => hS.2 a ((he a).1 ha)
    refine ⟨e, (hEmem e).2 heY, ?_, ?_⟩
    · intro a ha
      constructor
      · intro h
        exact (hinc e a).2 ⟨heY, ha, (he a).2 h⟩
      · intro h
        exact (he a).1 ((hinc e a).1 h).2.2
    · intro e' he' hr
      have he'Y : Y e' := (hEmem e').1 he'
      apply P.ambient_ext
      intro a
      constructor
      · intro h
        have ha := he'Y a h
        have hR' := (hinc e' a).2 ⟨he'Y, ha, h⟩
        exact (he a).2 ((hr a ha).2 hR')
      · intro h
        have ha := heY a h
        have hS' := (he a).1 h
        exact ((hinc e' a).1 ((hr a ha).1 hS')).2.2

theorem extension_axioms (hN : NFUAxioms N) : P.expansion.Axioms :=
  ⟨hN, P.f1, P.f2, P.f3, P.f4, P.lf, P.pr⟩

theorem domain_not_a_set
    (hstrict : ∀ n : Nat, ∃ x, C.domain x ∧ ¬ C.stage (C.std n) x) :
    ¬ ∃ a, N.isSet a ∧ ∀ x, N.mem x a ↔ P.expansion.domain x := by
  intro h
  obtain ⟨a, ha, hmem⟩ := h
  apply C.domain_not_internal hstrict
  apply (P.represent _).2
  exact ⟨a, ha, fun x => (hmem x).trans (P.domain_iff x)⟩

theorem all_sets_object (h : P.expansion.F3) (A : U)
    (hA : P.expansion.setOfSets A) : P.expansion.object A :=
  ⟨hA.1, fun x hx => h x (hA.2 x hx)⟩

end Presentation
end NFUTopos

end

section

/- NFUTopos/Shift.lean -/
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

end

section

/- NFUTopos/ZFCSpec.lean -/
namespace NFUTopos
universe u

/-- Pure first-order membership language, with named binders. -/
inductive ZFFormula where
  | eq : Nat → Nat → ZFFormula
  | mem : Nat → Nat → ZFFormula
  | bot : ZFFormula
  | imp : ZFFormula → ZFFormula → ZFFormula
  | all : Nat → ZFFormula → ZFFormula

namespace ZFFormula
def eval {U : Type u} (m : U → U → Prop) (v : Nat → U) : ZFFormula → Prop
  | .eq i j => v i = v j
  | .mem i j => m (v i) (v j)
  | .bot => False
  | .imp p q => eval m v p → eval m v q
  | .all i p => ∀ x : U, eval m (update v i x) p
end ZFFormula

/-- Model-level ZFC specification. Choice is in the equivalent disjoint-family
    formulation; Separation and Replacement range over the whole pure syntax.
    This is not an arithmetized proof predicate. -/
structure ZFCAxioms {U : Type u} (m : U → U → Prop) : Prop where
  nonempty : Nonempty U
  extensionality : ∀ a b, (∀ x, m x a ↔ m x b) → a = b
  empty : ∃ a, ∀ x, ¬ m x a
  pairing : ∀ a b, ∃ c, ∀ x, m x c ↔ x = a ∨ x = b
  union : ∀ a, ∃ b, ∀ x, m x b ↔ ∃ y, m y a ∧ m x y
  power : ∀ a, ∃ b, ∀ x, m x b ↔ ∀ y, m y x → m y a
  infinity : ∃ a, (∃ e, m e a ∧ ∀ x, ¬ m x e) ∧
    ∀ x, m x a → ∃ y, m y a ∧ ∀ z, m z y ↔ m z x ∨ z = x
  foundation : ∀ a, (∃ x, m x a) → ∃ x, m x a ∧ ∀ y, m y x → ¬ m y a
  separation : ∀ (p : ZFFormula) (v : Nat → U) (i : Nat) (a : U),
    ∃ b, ∀ x, m x b ↔ m x a ∧ p.eval m (update v i x)
  replacement : ∀ (p : ZFFormula) (v : Nat → U) (i j : Nat) (a : U), i ≠ j →
    (∀ x, m x a → ∃ y, p.eval m (update (update v i x) j y) ∧
      ∀ z, p.eval m (update (update v i x) j z) → z = y) →
    ∃ b, ∀ y, m y b ↔ ∃ x, m x a ∧ p.eval m (update (update v i x) j y)
  choice : ∀ a, (∀ x, m x a → ∃ y, m y x) →
    (∀ x y, m x a → m y a → x ≠ y → ∀ z, m z x → ¬ m z y) →
    ∃ c, ∀ x, m x a → ∃ y, m y x ∧ m y c ∧ ∀ z, m z x → m z c → z = y

def HasZFCModel : Prop := ∃ U : Type, ∃ m : U → U → Prop, ZFCAxioms m
end NFUTopos

end

section

/- NFUTopos/CategorySpec.lean -/
namespace NFUTopos
universe u

/-- Unique witness, written explicitly to keep the specification core-only. -/
def UniqueWitness {U : Type u} (p : U → Prop) : Prop :=
  ∃ x, p x ∧ ∀ y, p y → y = x

namespace Expansion
variable {U : Type u} (N : Expansion U)

def compositeEdge (g f x z : U) : Prop := ∃ y, N.edge f x y ∧ N.edge g y z

def compEquals (g f h : U) : Prop := ∀ x z, N.edge h x z ↔ N.compositeEdge g f x z

def identityGraph (A i : U) : Prop := N.morphism A A i ∧
  ∀ x y, N.edge i x y ↔ N.mem x A ∧ x = y

def categoryOperations : Prop :=
  (∀ A, N.object A → UniqueWitness (N.identityGraph A)) ∧
  (∀ A B C f g, N.morphism A B f → N.morphism B C g →
    UniqueWitness (fun h => N.morphism A C h ∧ N.compEquals g f h))

def terminal (T : U) : Prop := N.object T ∧
  ∀ X, N.object X → UniqueWitness (N.morphism X T)

def initial (O : U) : Prop := N.object O ∧
  ∀ X, N.object X → UniqueWitness (N.morphism O X)

def productCone (A B P p q : U) : Prop := N.morphism P A p ∧ N.morphism P B q ∧
  ∀ X f g, N.morphism X A f → N.morphism X B g →
    UniqueWitness (fun h => N.morphism X P h ∧ N.compEquals p h f ∧ N.compEquals q h g)

def commutes (g f k h : U) : Prop :=
  ∀ x z, N.compositeEdge g f x z ↔ N.compositeEdge k h x z

def equalizerCone (A B f g E e : U) : Prop := N.morphism E A e ∧ N.commutes f e g e ∧
  ∀ X h, N.morphism X A h → N.commutes f h g h →
    UniqueWitness (fun u => N.morphism X E u ∧ N.compEquals e u h)

def monic (B A m : U) : Prop := N.morphism B A m ∧
  ∀ X f g, N.morphism X B f → N.morphism X B g → N.commutes m f m g → f = g

def pullbackCone (A B C f g P p q : U) : Prop :=
  N.morphism P A p ∧ N.morphism P B q ∧ N.commutes f p g q ∧
  ∀ X a b, N.morphism X A a → N.morphism X B b → N.commutes f a g b →
    UniqueWitness (fun h => N.morphism X P h ∧ N.compEquals p h a ∧ N.compEquals q h b)

def classifier (T Omega truth : U) : Prop := N.terminal T ∧ N.morphism T Omega truth ∧
  ∀ B A m, N.monic B A m →
    UniqueWitness (fun chi => N.morphism A Omega chi ∧
      ∃ bang, N.morphism B T bang ∧ N.pullbackCone A T Omega chi truth B m bang)

def exponential (A B E P p q ev : U) : Prop :=
  N.productCone E A P p q ∧ N.morphism P B ev ∧
  ∀ X Q r s f, N.productCone X A Q r s → N.morphism Q B f →
    UniqueWitness (fun h => N.morphism X E h ∧
      ∃ k, N.morphism Q P k ∧ N.commutes p k h r ∧
        N.compEquals q k s ∧ N.compEquals ev k f)

/-- Finite limits by terminal, binary products, and equalizers; exponentials
    and classifier stated via their full universal properties. The category
    laws are to be derived using extensionality and relational composition. -/
def ElementaryTopos : Prop := N.categoryOperations ∧
  (∃ T, N.terminal T) ∧
  (∀ A B, N.object A → N.object B → ∃ P p q, N.productCone A B P p q) ∧
  (∀ A B f g, N.morphism A B f → N.morphism A B g → ∃ E e, N.equalizerCone A B f g E e) ∧
  (∀ A B, N.object A → N.object B → ∃ E P p q ev, N.exponential A B E P p q ev) ∧
  (∃ T Omega truth, N.classifier T Omega truth)

def Nondegenerate : Prop := ∃ O T, N.initial O ∧ N.terminal T ∧
  ¬ ∃ f, N.morphism T O f

def AllSetsObjects : Prop := ∀ A, N.setOfSets A → N.object A

def AllSetsIsObject : Prop := ∃ A, N.object A ∧ ∀ x, N.mem x A ↔ N.isSet x

def NoDomainSet : Prop := ¬ ∃ A, N.isSet A ∧ ∀ x, N.mem x A ↔ N.domain x

def NoDominatingObject : Prop := ∀ A, N.object A → ∃ B, N.object B ∧ ¬ ∃ g, N.monic B A g

def NoEmptyDomainSet : Prop := ¬ ∃ A, N.isSet A ∧ ∀ x,
  N.mem x A ↔ Empty N.toSignature x ∧ N.domain x

end Expansion
end NFUTopos

end

section

/- NFUTopos/Goals.lean -/
namespace NFUTopos

def HasTargetModel : Prop := ∃ U : Type, ∃ N : Expansion U,
  N.Axioms ∧ N.products ∧ N.ElementaryTopos ∧ N.Nondegenerate ∧
  N.AllSetsObjects ∧ N.AllSetsIsObject ∧ N.NoDomainSet ∧ N.NoEmptyDomainSet ∧ N.NoDominatingObject

/-- FROZEN MODEL-EXISTENCE ENDPOINT. Not the yet-unencoded syntactic
    consistency statement. No proof of this proposition is supplied in V0.1. -/
def RelativeModelGoal : Prop := HasZFCModel → HasTargetModel

/-- Separate theorem target: the topos follows from the exact axioms, not
    only from the special rank-cut model. -/
def ToposFromAxiomsGoal : Prop := ∀ (U : Type) (N : Expansion U), N.Axioms →
  N.ElementaryTopos ∧ N.Nondegenerate ∧ N.AllSetsObjects ∧ N.AllSetsIsObject ∧ N.NoDominatingObject
end NFUTopos

end

section

/- NFUTopos/CategoryLemmas.lean -/
namespace NFUTopos
universe u
namespace Expansion
variable {U : Type u} {N : Expansion U}

theorem sets_are_objects (h : N.Axioms) : N.AllSetsObjects := by
  intro A hA
  exact ⟨hA.1, fun x hx => h.f3 x (hA.2 x hx)⟩

theorem all_sets_is_object (h : N.Axioms) : N.AllSetsIsObject := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨A, hA, hm⟩ := h.base.comprehension
    (Formula.isSet (Term.var 0)) (fun _ => 0) (fun _ => d) 0 (by trivial)
  have he : ∀ x, N.mem x A ↔ N.isSet x := by
    intro x
    simpa [Formula.eval, Term.eval, update] using hm x
  exact ⟨A, sets_are_objects h A ⟨hA, fun x hx => (he x).1 hx⟩, he⟩

theorem coded_product_object (h : N.Axioms) {A B P : U}
    (hp : N.product A B P) : N.object P := by
  refine ⟨hp.1, ?_⟩
  intro z hz
  obtain ⟨a, b, u, v, _, _, hu, hv, he⟩ := (hp.2 z).1 hz
  rw [he]
  exact h.f4 a u b v hu hv

theorem edge_typed (h : N.Axioms) {A B g a b : U}
    (hg : N.morphism A B g) (hedge : N.edge g a b) : N.mem a A ∧ N.mem b B := by
  obtain ⟨u, v, hu, hv, hm⟩ := hedge
  obtain ⟨a', b', u', v', ha', hb', hu', hv', hp⟩ := hg.2.2.2.1 _ hm
  obtain ⟨hue, hve⟩ := h.base.pair_injective u v u' v' hp
  have hae := (h.f1 a u a' u' hu hu').2 hue
  have hbe := (h.f1 b v b' v' hv hv').2 hve
  rw [hae, hbe]
  exact ⟨ha', hb'⟩

theorem graph_inclusion_of_edges (h : N.Axioms) {A B g k : U}
    (hg : N.morphism A B g) (hk : N.morphism A B k)
    (hedges : ∀ a b, N.edge g a b → N.edge k a b) :
    ∀ z, N.mem z g → N.mem z k := by
  intro z hz
  obtain ⟨a, b, u, v, _, _, hu, hv, hp⟩ := hg.2.2.2.1 z hz
  have hz' : N.mem (N.pair u v) g := by
    rw [← hp]
    exact hz
  have hedge : N.edge g a b := ⟨u, v, hu, hv, hz'⟩
  obtain ⟨u', v', hu', hv', hm⟩ := hedges a b hedge
  have hue := (h.f1 a u a u' hu hu').1 rfl
  have hve := (h.f1 b v b v' hv hv').1 rfl
  rw [hp, hue, hve]
  exact hm

theorem morphism_ext (h : N.Axioms) {A B g k : U}
    (hg : N.morphism A B g) (hk : N.morphism A B k)
    (he : ∀ a b, N.edge g a b ↔ N.edge k a b) : g = k := by
  apply h.base.extensionality g k hg.2.2.1 hk.2.2.1
  intro z
  exact ⟨graph_inclusion_of_edges h hg hk (fun a b => (he a b).1) z,
    graph_inclusion_of_edges h hk hg (fun a b => (he a b).2) z⟩

end Expansion
end NFUTopos

end

section

/- NFUTopos/ComprehensionInstances.lean -/
/- Concrete comprehension instances for the categorical construction. Every
   instance below is an ordinary NFU formula with an explicit stratification. -/
namespace NFUTopos
universe u
namespace Formula

def neg (p : Formula) : Formula := .imp p .bot
def con (p q : Formula) : Formula := neg (.imp p (neg q))
def dis (p q : Formula) : Formula := .imp (neg p) q
def ex (i : Nat) (p : Formula) : Formula := neg (.all i (neg p))

@[simp] theorem eval_neg {U : Type u} (N : Signature U) (v : Nat → U) (p : Formula) :
    (neg p).eval N v ↔ ¬ p.eval N v := Iff.rfl
@[simp] theorem eval_con {U : Type u} (N : Signature U) (v : Nat → U) (p q : Formula) :
    (con p q).eval N v ↔ p.eval N v ∧ q.eval N v := by
  classical
  change (¬ (p.eval N v → ¬ q.eval N v)) ↔ _
  constructor
  · intro h
    exact ⟨Classical.byContradiction (fun hp => h (fun hpp => False.elim (hp hpp))),
      Classical.byContradiction (fun hq => h (fun _ => hq))⟩
  · intro h hn
    exact hn h.1 h.2
@[simp] theorem eval_dis {U : Type u} (N : Signature U) (v : Nat → U) (p q : Formula) :
    (dis p q).eval N v ↔ p.eval N v ∨ q.eval N v := by
  classical
  change (¬ p.eval N v → q.eval N v) ↔ _
  constructor
  · intro h
    by_cases hp : p.eval N v
    · exact Or.inl hp
    · exact Or.inr (h hp)
  · intro h hp
    exact h.elim (fun hh => False.elim (hp hh)) id
@[simp] theorem eval_ex {U : Type u} (N : Signature U) (v : Nat → U) (i : Nat) (p : Formula) :
    (ex i p).eval N v ↔ ∃ x : U, p.eval N (update v i x) := by
  classical
  change (¬ ∀ x : U, ¬ p.eval N (update v i x)) ↔ _
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    exact h (fun x hx => hn ⟨x,hx⟩)
  · rintro ⟨x,hx⟩ h
    exact h x hx
end Formula

namespace Expansion
namespace Instances
variable {U : Type u} {N : Expansion U} (h : N.Axioms)

include h in
theorem empty_instance  :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ ¬ (z = z) := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.neg (Formula.eq (.var 0) (.var 0)))
    (fun i => 0)
    (fun i => d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

include h in
theorem singleton_instance (a : U) :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ z = a := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.eq (.var 0) (.var 1))
    (fun i => 0)
    (fun i => if i = 1 then a else d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

include h in
theorem two_instance (a b : U) :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ (z = a ∨ z = b) := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.dis (Formula.eq (.var 0) (.var 1)) (Formula.eq (.var 0) (.var 2)))
    (fun i => 0)
    (fun i => if i = 1 then a else if i = 2 then b else d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

include h in
theorem encode_instance (r lA lB : U) :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ (∃ a : U, (∃ b : U, (∃ u : U, (∃ w : U, (N.mem (N.pair a b) r ∧ (N.mem (N.pair a u) lA ∧ (N.mem (N.pair b w) lB ∧ z = (N.pair u w)))))))) := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.ex 4 (Formula.ex 5 (Formula.ex 6 (Formula.ex 7 (Formula.con (Formula.mem (.pair (.var 4) (.var 5)) (.var 1)) (Formula.con (Formula.mem (.pair (.var 4) (.var 6)) (.var 2)) (Formula.con (Formula.mem (.pair (.var 5) (.var 7)) (.var 3)) (Formula.eq (.var 0) (.pair (.var 6) (.var 7))))))))))
    (fun i => if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 1 else 0)
    (fun i => if i = 1 then r else if i = 2 then lA else if i = 3 then lB else d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

include h in
theorem decode_instance (g lA lB : U) :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ (∃ a : U, (∃ b : U, (∃ u : U, (∃ w : U, (N.mem (N.pair u w) g ∧ (N.mem (N.pair a u) lA ∧ (N.mem (N.pair b w) lB ∧ z = (N.pair a b)))))))) := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.ex 4 (Formula.ex 5 (Formula.ex 6 (Formula.ex 7 (Formula.con (Formula.mem (.pair (.var 6) (.var 7)) (.var 1)) (Formula.con (Formula.mem (.pair (.var 4) (.var 6)) (.var 2)) (Formula.con (Formula.mem (.pair (.var 5) (.var 7)) (.var 3)) (Formula.eq (.var 0) (.pair (.var 4) (.var 5))))))))))
    (fun i => if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 1 else 0)
    (fun i => if i = 1 then g else if i = 2 then lA else if i = 3 then lB else d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

include h in
theorem id_instance (A : U) :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ (∃ a : U, (N.mem a A ∧ z = (N.pair a a))) := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.ex 2 (Formula.con (Formula.mem (.var 2) (.var 1)) (Formula.eq (.var 0) (.pair (.var 2) (.var 2)))))
    (fun i => if i = 1 then 1 else 0)
    (fun i => if i = 1 then A else d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

include h in
theorem comp_instance (f g : U) :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ (∃ a : U, (∃ b : U, (∃ c : U, (N.mem (N.pair a b) f ∧ (N.mem (N.pair b c) g ∧ z = (N.pair a c)))))) := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.ex 3 (Formula.ex 4 (Formula.ex 5 (Formula.con (Formula.mem (.pair (.var 3) (.var 4)) (.var 1)) (Formula.con (Formula.mem (.pair (.var 4) (.var 5)) (.var 2)) (Formula.eq (.var 0) (.pair (.var 3) (.var 5))))))))
    (fun i => if i = 1 then 1 else if i = 2 then 1 else 0)
    (fun i => if i = 1 then f else if i = 2 then g else d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

include h in
theorem constant_instance (A c : U) :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ (∃ a : U, (N.mem a A ∧ z = (N.pair a c))) := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.ex 3 (Formula.con (Formula.mem (.var 3) (.var 1)) (Formula.eq (.var 0) (.pair (.var 3) (.var 2)))))
    (fun i => if i = 1 then 1 else 0)
    (fun i => if i = 1 then A else if i = 2 then c else d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

include h in
theorem prod_instance (lA lB : U) :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ (∃ a : U, (∃ b : U, (∃ u : U, (∃ w : U, (N.mem (N.pair a u) lA ∧ (N.mem (N.pair b w) lB ∧ z = (N.pair u w))))))) := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.ex 3 (Formula.ex 4 (Formula.ex 5 (Formula.ex 6 (Formula.con (Formula.mem (.pair (.var 3) (.var 5)) (.var 1)) (Formula.con (Formula.mem (.pair (.var 4) (.var 6)) (.var 2)) (Formula.eq (.var 0) (.pair (.var 5) (.var 6)))))))))
    (fun i => if i = 1 then 1 else if i = 2 then 1 else 0)
    (fun i => if i = 1 then lA else if i = 2 then lB else d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

include h in
theorem fst_instance (lA lB : U) :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ (∃ a : U, (∃ b : U, (∃ u : U, (∃ w : U, (N.mem (N.pair a u) lA ∧ (N.mem (N.pair b w) lB ∧ z = (N.pair (N.pair u w) a))))))) := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.ex 3 (Formula.ex 4 (Formula.ex 5 (Formula.ex 6 (Formula.con (Formula.mem (.pair (.var 3) (.var 5)) (.var 1)) (Formula.con (Formula.mem (.pair (.var 4) (.var 6)) (.var 2)) (Formula.eq (.var 0) (.pair (.pair (.var 5) (.var 6)) (.var 3)))))))))
    (fun i => if i = 1 then 1 else if i = 2 then 1 else 0)
    (fun i => if i = 1 then lA else if i = 2 then lB else d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

include h in
theorem snd_instance (lA lB : U) :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ (∃ a : U, (∃ b : U, (∃ u : U, (∃ w : U, (N.mem (N.pair a u) lA ∧ (N.mem (N.pair b w) lB ∧ z = (N.pair (N.pair u w) b))))))) := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.ex 3 (Formula.ex 4 (Formula.ex 5 (Formula.ex 6 (Formula.con (Formula.mem (.pair (.var 3) (.var 5)) (.var 1)) (Formula.con (Formula.mem (.pair (.var 4) (.var 6)) (.var 2)) (Formula.eq (.var 0) (.pair (.pair (.var 5) (.var 6)) (.var 4)))))))))
    (fun i => if i = 1 then 1 else if i = 2 then 1 else 0)
    (fun i => if i = 1 then lA else if i = 2 then lB else d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

include h in
theorem pairing_instance (f g lA lB : U) :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ (∃ x : U, (∃ a : U, (∃ b : U, (∃ u : U, (∃ w : U, (N.mem (N.pair x a) f ∧ (N.mem (N.pair x b) g ∧ (N.mem (N.pair a u) lA ∧ (N.mem (N.pair b w) lB ∧ z = (N.pair x (N.pair u w))))))))))) := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.ex 5 (Formula.ex 6 (Formula.ex 7 (Formula.ex 8 (Formula.ex 9 (Formula.con (Formula.mem (.pair (.var 5) (.var 6)) (.var 1)) (Formula.con (Formula.mem (.pair (.var 5) (.var 7)) (.var 2)) (Formula.con (Formula.mem (.pair (.var 6) (.var 8)) (.var 3)) (Formula.con (Formula.mem (.pair (.var 7) (.var 9)) (.var 4)) (Formula.eq (.var 0) (.pair (.var 5) (.pair (.var 8) (.var 9)))))))))))))
    (fun i => if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 1 else if i = 4 then 1 else 0)
    (fun i => if i = 1 then f else if i = 2 then g else if i = 3 then lA else if i = 4 then lB else d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

include h in
theorem mediator_instance (f g p1 p2 : U) :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ (∃ x : U, (∃ w : U, (∃ a : U, (∃ b : U, (N.mem (N.pair x a) f ∧ (N.mem (N.pair x b) g ∧ (N.mem (N.pair w a) p1 ∧ (N.mem (N.pair w b) p2 ∧ z = (N.pair x w))))))))) := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.ex 5 (Formula.ex 6 (Formula.ex 7 (Formula.ex 8 (Formula.con (Formula.mem (.pair (.var 5) (.var 7)) (.var 1)) (Formula.con (Formula.mem (.pair (.var 5) (.var 8)) (.var 2)) (Formula.con (Formula.mem (.pair (.var 6) (.var 7)) (.var 3)) (Formula.con (Formula.mem (.pair (.var 6) (.var 8)) (.var 4)) (Formula.eq (.var 0) (.pair (.var 5) (.var 6)))))))))))
    (fun i => if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 1 else if i = 4 then 1 else 0)
    (fun i => if i = 1 then f else if i = 2 then g else if i = 3 then p1 else if i = 4 then p2 else d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

include h in
theorem equalizer_instance (A f g : U) :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ (N.mem z A ∧ (∃ b : U, (N.mem (N.pair z b) f ∧ N.mem (N.pair z b) g))) := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.con (Formula.mem (.var 0) (.var 1)) (Formula.ex 4 (Formula.con (Formula.mem (.pair (.var 0) (.var 4)) (.var 2)) (Formula.mem (.pair (.var 0) (.var 4)) (.var 3)))))
    (fun i => if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 1 else 0)
    (fun i => if i = 1 then A else if i = 2 then f else if i = 3 then g else d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

include h in
theorem inverse_image_instance (f g : U) :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ (∃ x : U, (∃ b : U, (∃ a : U, (N.mem (N.pair x a) f ∧ (N.mem (N.pair b a) g ∧ z = (N.pair x b)))))) := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.ex 3 (Formula.ex 4 (Formula.ex 5 (Formula.con (Formula.mem (.pair (.var 3) (.var 5)) (.var 1)) (Formula.con (Formula.mem (.pair (.var 4) (.var 5)) (.var 2)) (Formula.eq (.var 0) (.pair (.var 3) (.var 4))))))))
    (fun i => if i = 1 then 1 else if i = 2 then 1 else 0)
    (fun i => if i = 1 then f else if i = 2 then g else d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

include h in
theorem mono_diag_instance (A R m : U) :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ (N.mem z A ∧ (∃ e : U, (N.mem (N.pair e z) m ∧ ¬ (N.mem (N.pair e z) R)))) := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.con (Formula.mem (.var 0) (.var 1)) (Formula.ex 4 (Formula.con (Formula.mem (.pair (.var 4) (.var 0)) (.var 3)) (Formula.neg (Formula.mem (.pair (.var 4) (.var 0)) (.var 2))))))
    (fun i => if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 1 else 0)
    (fun i => if i = 1 then A else if i = 2 then R else if i = 3 then m else d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

include h in
theorem diagonal_instance (A R g : U) :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ (N.mem z A ∧ ¬ ((∃ e : U, (N.mem (N.pair z e) g ∧ N.mem (N.pair e z) R)))) := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.con (Formula.mem (.var 0) (.var 1)) (Formula.neg (Formula.ex 4 (Formula.con (Formula.mem (.pair (.var 0) (.var 4)) (.var 3)) (Formula.mem (.pair (.var 4) (.var 0)) (.var 2))))))
    (fun i => if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 1 else 0)
    (fun i => if i = 1 then A else if i = 2 then R else if i = 3 then g else d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

include h in
theorem characteristic_instance (A r yes no : U) :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ (∃ a : U, (N.mem a A ∧ (((∃ b : U, N.mem (N.pair b a) r) ∧ z = (N.pair a yes)) ∨ (¬ ((∃ b : U, N.mem (N.pair b a) r)) ∧ z = (N.pair a no))))) := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.ex 5 (Formula.con (Formula.mem (.var 5) (.var 1)) (Formula.dis (Formula.con (Formula.ex 6 (Formula.mem (.pair (.var 6) (.var 5)) (.var 2))) (Formula.eq (.var 0) (.pair (.var 5) (.var 3)))) (Formula.con (Formula.neg (Formula.ex 6 (Formula.mem (.pair (.var 6) (.var 5)) (.var 2)))) (Formula.eq (.var 0) (.pair (.var 5) (.var 4)))))))
    (fun i => if i = 1 then 1 else if i = 2 then 1 else 0)
    (fun i => if i = 1 then A else if i = 2 then r else if i = 3 then yes else if i = 4 then no else d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

include h in
theorem functional_instance (A B E0 p1 p2 R : U) :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ (N.mem z E0 ∧ (∀ a : U, (N.mem a A → (∃ b : U, (N.mem b B ∧ ((∃ p : U, (N.mem (N.pair p a) p1 ∧ (N.mem (N.pair p b) p2 ∧ N.mem (N.pair z p) R))) ∧ (∀ c : U, ((N.mem c B ∧ (∃ pprime : U, (N.mem (N.pair pprime a) p1 ∧ (N.mem (N.pair pprime c) p2 ∧ N.mem (N.pair z pprime) R)))) → c = b)))))))) := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.con (Formula.mem (.var 0) (.var 3)) (Formula.all 7 (Formula.imp (Formula.mem (.var 7) (.var 1)) (Formula.ex 8 (Formula.con (Formula.mem (.var 8) (.var 2)) (Formula.con (Formula.ex 9 (Formula.con (Formula.mem (.pair (.var 9) (.var 7)) (.var 4)) (Formula.con (Formula.mem (.pair (.var 9) (.var 8)) (.var 5)) (Formula.mem (.pair (.var 0) (.var 9)) (.var 6))))) (Formula.all 10 (Formula.imp (Formula.con (Formula.mem (.var 10) (.var 2)) (Formula.ex 11 (Formula.con (Formula.mem (.pair (.var 11) (.var 7)) (.var 4)) (Formula.con (Formula.mem (.pair (.var 11) (.var 10)) (.var 5)) (Formula.mem (.pair (.var 0) (.var 11)) (.var 6)))))) (Formula.eq (.var 10) (.var 8))))))))))
    (fun i => if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 1 else if i = 4 then 1 else if i = 5 then 1 else if i = 6 then 1 else 0)
    (fun i => if i = 1 then A else if i = 2 then B else if i = 3 then E0 else if i = 4 then p1 else if i = 5 then p2 else if i = 6 then R else d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

include h in
theorem evaluation_instance (r s p1 p2 R : U) :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ (∃ q : U, (∃ e : U, (∃ a : U, (∃ b : U, (N.mem (N.pair q e) r ∧ (N.mem (N.pair q a) s ∧ ((∃ p : U, (N.mem (N.pair p a) p1 ∧ (N.mem (N.pair p b) p2 ∧ N.mem (N.pair e p) R))) ∧ z = (N.pair q b)))))))) := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.ex 6 (Formula.ex 7 (Formula.ex 8 (Formula.ex 9 (Formula.con (Formula.mem (.pair (.var 6) (.var 7)) (.var 1)) (Formula.con (Formula.mem (.pair (.var 6) (.var 8)) (.var 2)) (Formula.con (Formula.ex 10 (Formula.con (Formula.mem (.pair (.var 10) (.var 8)) (.var 3)) (Formula.con (Formula.mem (.pair (.var 10) (.var 9)) (.var 4)) (Formula.mem (.pair (.var 7) (.var 10)) (.var 5))))) (Formula.eq (.var 0) (.pair (.var 6) (.var 9))))))))))
    (fun i => if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 1 else if i = 4 then 1 else if i = 5 then 1 else 0)
    (fun i => if i = 1 then r else if i = 2 then s else if i = 3 then p1 else if i = 4 then p2 else if i = 5 then R else d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

include h in
theorem section_instance (P p1 p2 r s f x : U) :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ (N.mem z P ∧ (∃ a : U, (∃ b : U, (∃ q : U, (N.mem (N.pair z a) p1 ∧ (N.mem (N.pair z b) p2 ∧ (N.mem (N.pair q x) r ∧ (N.mem (N.pair q a) s ∧ N.mem (N.pair q b) f)))))))) := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.con (Formula.mem (.var 0) (.var 1)) (Formula.ex 8 (Formula.ex 9 (Formula.ex 10 (Formula.con (Formula.mem (.pair (.var 0) (.var 8)) (.var 2)) (Formula.con (Formula.mem (.pair (.var 0) (.var 9)) (.var 3)) (Formula.con (Formula.mem (.pair (.var 10) (.var 7)) (.var 4)) (Formula.con (Formula.mem (.pair (.var 10) (.var 8)) (.var 5)) (Formula.mem (.pair (.var 10) (.var 9)) (.var 6))))))))))
    (fun i => if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 1 else if i = 4 then 1 else if i = 5 then 1 else if i = 6 then 1 else 0)
    (fun i => if i = 1 then P else if i = 2 then p1 else if i = 3 then p2 else if i = 4 then r else if i = 5 then s else if i = 6 then f else if i = 7 then x else d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

include h in
theorem curry_instance (X E P p1 p2 r s f R : U) :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ (∃ x : U, (∃ e : U, (N.mem x X ∧ (N.mem e E ∧ ((∀ p : U, (N.mem p P → ((N.mem (N.pair e p) R → (∃ a : U, (∃ b : U, (∃ q : U, (N.mem (N.pair p a) p1 ∧ (N.mem (N.pair p b) p2 ∧ (N.mem (N.pair q x) r ∧ (N.mem (N.pair q a) s ∧ N.mem (N.pair q b) f)))))))) ∧ ((∃ a : U, (∃ b : U, (∃ q : U, (N.mem (N.pair p a) p1 ∧ (N.mem (N.pair p b) p2 ∧ (N.mem (N.pair q x) r ∧ (N.mem (N.pair q a) s ∧ N.mem (N.pair q b) f))))))) → N.mem (N.pair e p) R)))) ∧ z = (N.pair x e)))))) := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.ex 10 (Formula.ex 11 (Formula.con (Formula.mem (.var 10) (.var 1)) (Formula.con (Formula.mem (.var 11) (.var 2)) (Formula.con (Formula.all 12 (Formula.imp (Formula.mem (.var 12) (.var 3)) (Formula.con (Formula.imp (Formula.mem (.pair (.var 11) (.var 12)) (.var 9)) (Formula.ex 13 (Formula.ex 14 (Formula.ex 15 (Formula.con (Formula.mem (.pair (.var 12) (.var 13)) (.var 4)) (Formula.con (Formula.mem (.pair (.var 12) (.var 14)) (.var 5)) (Formula.con (Formula.mem (.pair (.var 15) (.var 10)) (.var 6)) (Formula.con (Formula.mem (.pair (.var 15) (.var 13)) (.var 7)) (Formula.mem (.pair (.var 15) (.var 14)) (.var 8)))))))))) (Formula.imp (Formula.ex 13 (Formula.ex 14 (Formula.ex 15 (Formula.con (Formula.mem (.pair (.var 12) (.var 13)) (.var 4)) (Formula.con (Formula.mem (.pair (.var 12) (.var 14)) (.var 5)) (Formula.con (Formula.mem (.pair (.var 15) (.var 10)) (.var 6)) (Formula.con (Formula.mem (.pair (.var 15) (.var 13)) (.var 7)) (Formula.mem (.pair (.var 15) (.var 14)) (.var 8))))))))) (Formula.mem (.pair (.var 11) (.var 12)) (.var 9)))))) (Formula.eq (.var 0) (.pair (.var 10) (.var 11))))))))
    (fun i => if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 1 else if i = 4 then 1 else if i = 5 then 1 else if i = 6 then 1 else if i = 7 then 1 else if i = 8 then 1 else if i = 9 then 1 else 0)
    (fun i => if i = 1 then X else if i = 2 then E else if i = 3 then P else if i = 4 then p1 else if i = 5 then p2 else if i = 6 then r else if i = 7 then s else if i = 8 then f else if i = 9 then R else d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

include h in
theorem union_instance (A B : U) :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ (N.mem z A ∨ N.mem z B) := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.dis (Formula.mem (.var 0) (.var 1)) (Formula.mem (.var 0) (.var 2)))
    (fun i => if i = 1 then 1 else if i = 2 then 1 else 0)
    (fun i => if i = 1 then A else if i = 2 then B else d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

end Instances
end Expansion
end NFUTopos

end

section

/- NFUTopos/GraphCalculus.lean -/
namespace NFUTopos
universe u
namespace Expansion
variable {U : Type u} {N : Expansion U}

/-- Exact ordinary graph of a relation. This is a metatheoretic predicate;
    existence is established by explicit comprehension instances, not assumed. -/
def Raw (N : Expansion U) (g : U) (R : U → U → Prop) : Prop :=
  N.isSet g ∧ ∀ z, N.mem z g ↔ ∃ a b, R a b ∧ z = N.pair a b

def Functional (N : Expansion U) (A B : U) (R : U → U → Prop) : Prop :=
  (∀ a b, R a b → N.mem a A ∧ N.mem b B) ∧
  (∀ a, N.mem a A → ∃ b, R a b) ∧
  (∀ a b c, R a b → R a c → b = c)

variable (h : N.Axioms)

include h in
theorem raw_edge {g : U} {R : U → U → Prop} (hr : N.Raw g R) (a b : U) :
    N.mem (N.pair a b) g ↔ R a b := by
  constructor
  · intro hm
    obtain ⟨x,y,hR,he⟩ := (hr.2 _).1 hm
    obtain ⟨ha,hb⟩ := h.base.pair_injective _ _ _ _ he
    simpa only [ha,hb] using hR
  · intro hm
    exact (hr.2 _).2 ⟨a,b,hm,rfl⟩

include h in
theorem lf_raw (A : U) (ha : N.object A) :
    ∃ g, N.Raw g (fun x y => N.mem x A ∧ N.F x y) := by
  obtain ⟨g,hg,hm⟩ := h.lf A ha
  refine ⟨g,hg,fun z => ⟨?_, ?_⟩⟩
  · intro hz
    obtain ⟨x,y,hx,hxy,he⟩ := (hm z).1 hz
    exact ⟨x,y,⟨hx,hxy⟩,he⟩
  · rintro ⟨x,y,⟨hx,hxy⟩,he⟩
    exact (hm z).2 ⟨x,y,hx,hxy,he⟩

include h in
theorem edge_functional {A B g : U} (hg : N.morphism A B g) :
    N.Functional A B (N.edge g) := by
  refine ⟨fun a b hab => edge_typed h hg hab, ?_, ?_⟩
  · intro a ha
    obtain ⟨b,_,hb,_⟩ := hg.2.2.2.2 a ha
    exact ⟨b,hb⟩
  · intro a b c hb hc
    obtain ⟨d,_,hd,hu⟩ := hg.2.2.2.2 a (edge_typed h hg hb).1
    exact (hu b (edge_typed h hg hb).2 hb).trans (hu c (edge_typed h hg hc).2 hc).symm

include h in
theorem raw_of_morphism {A B g : U} (hg : N.morphism A B g) :
    ∃ r, N.Raw r (N.edge g) := by
  obtain ⟨lA,hA⟩ := lf_raw h A hg.1
  obtain ⟨lB,hB⟩ := lf_raw h B hg.2.1
  obtain ⟨r,hr,hm⟩ := Instances.decode_instance h g lA lB
  refine ⟨r,hr,?_⟩
  intro z
  constructor
  · intro hz
    obtain ⟨a,b,u,w,hg',ha,hb,he⟩ := (hm z).1 hz
    exact ⟨a,b,⟨u,w,((raw_edge h hA a u).1 ha).2,
      ((raw_edge h hB b w).1 hb).2,hg'⟩,he⟩
  · rintro ⟨a,b,hedge,he⟩
    obtain ⟨ha,hb⟩ := edge_typed h hg hedge
    obtain ⟨u,w,hu,hw,hg'⟩ := hedge
    exact (hm z).2 ⟨a,b,u,w,hg',(raw_edge h hA a u).2 ⟨ha,hu⟩,
      (raw_edge h hB b w).2 ⟨hb,hw⟩,he⟩

include h in
theorem morphism_of_raw {A B r : U} {R : U → U → Prop}
    (hA : N.object A) (hB : N.object B) (hr : N.Raw r R)
    (hf : N.Functional A B R) :
    ∃ g, N.morphism A B g ∧ ∀ a b, N.edge g a b ↔ R a b := by
  obtain ⟨lA,hlA⟩ := lf_raw h A hA
  obtain ⟨lB,hlB⟩ := lf_raw h B hB
  obtain ⟨g,hg,hm⟩ := Instances.encode_instance h r lA lB
  have he : ∀ a b, N.edge g a b ↔ R a b := by
    intro a b
    constructor
    · rintro ⟨u,w,hu,hw,hp⟩
      obtain ⟨a',b',u',w',hr',h1,h2,heq⟩ := (hm _).1 hp
      obtain ⟨eu,ew⟩ := h.base.pair_injective _ _ _ _ heq
      have hu' := ((raw_edge h hlA a' u').1 h1).2
      have hw' := ((raw_edge h hlB b' w').1 h2).2
      have ea := (h.f1 _ _ _ _ hu hu').2 eu
      have eb := (h.f1 _ _ _ _ hw hw').2 ew
      have hh := (raw_edge h hr a' b').1 hr'
      simpa only [ea,eb] using hh
    · intro hab
      obtain ⟨ha,hb⟩ := hf.1 a b hab
      obtain ⟨u,hu⟩ := hA.2 a ha
      obtain ⟨w,hw⟩ := hB.2 b hb
      exact ⟨u,w,hu,hw,(hm _).2 ⟨a,b,u,w,(raw_edge h hr a b).2 hab,
        (raw_edge h hlA a u).2 ⟨ha,hu⟩,(raw_edge h hlB b w).2 ⟨hb,hw⟩,rfl⟩⟩
  refine ⟨g,⟨hA,hB,hg,?_,?_⟩,he⟩
  · intro z hz
    obtain ⟨a,b,u,w,_,ha,hb,heq⟩ := (hm z).1 hz
    obtain ⟨ha',hu⟩ := (raw_edge h hlA a u).1 ha
    obtain ⟨hb',hw⟩ := (raw_edge h hlB b w).1 hb
    exact ⟨a,b,u,w,ha',hb',hu,hw,heq⟩
  · intro a ha
    obtain ⟨b,hab⟩ := hf.2.1 a ha
    exact ⟨b,(hf.1 a b hab).2,(he a b).2 hab,
      fun b' _ hb' => hf.2.2 a b' b ((he a b').1 hb') hab⟩

theorem raw_congr {r : U} {R S : U → U → Prop} (hr : N.Raw r R)
    (he : ∀ a b, R a b ↔ S a b) : N.Raw r S := by
  refine ⟨hr.1,?_⟩
  intro z
  constructor
  · intro hz
    obtain ⟨a,b,hab,e⟩ := (hr.2 z).1 hz
    exact ⟨a,b,(he a b).1 hab,e⟩
  · rintro ⟨a,b,hab,e⟩
    exact (hr.2 z).2 ⟨a,b,(he a b).2 hab,e⟩

include h in
theorem raw_id (A : U) : ∃ r, N.Raw r (fun a b => N.mem a A ∧ a = b) := by
  obtain ⟨r,hr,hm⟩ := Instances.id_instance h A
  refine ⟨r,hr,?_⟩
  intro z
  constructor
  · intro hz
    obtain ⟨a,ha,e⟩ := (hm z).1 hz
    exact ⟨a,a,⟨ha,rfl⟩,e⟩
  · rintro ⟨a,b,⟨ha,e⟩,he⟩
    subst b
    exact (hm z).2 ⟨a,ha,he⟩

include h in
theorem inclusion (A B : U) (hA : N.object A) (hB : N.object B)
    (hs : ∀ a, N.mem a A → N.mem a B) :
    ∃ g, N.morphism A B g ∧ ∀ a b, N.edge g a b ↔ N.mem a A ∧ a = b := by
  obtain ⟨r,hr⟩ := raw_id h A
  apply morphism_of_raw h hA hB hr
  refine ⟨?_,?_,?_⟩
  · rintro a b ⟨ha,e⟩
    exact ⟨ha,e ▸ hs a ha⟩
  · intro a ha
    exact ⟨a,ha,rfl⟩
  · rintro a b c ⟨_,hb⟩ ⟨_,hc⟩
    exact hb.symm.trans hc

include h in
theorem identity_exists (A : U) (hA : N.object A) : UniqueWitness (N.identityGraph A) := by
  obtain ⟨g,hg,he⟩ := inclusion h A A hA hA (fun _ ha => ha)
  exact ⟨g,⟨hg,he⟩,fun y hy => morphism_ext h hy.1 hg (fun a b => (hy.2 a b).trans (he a b).symm)⟩

include h in
theorem raw_composition {A B C f g : U} (hf : N.morphism A B f) (hg : N.morphism B C g) :
    ∃ r, N.Raw r (N.compositeEdge g f) := by
  obtain ⟨rf,hrf⟩ := raw_of_morphism h hf
  obtain ⟨rg,hrg⟩ := raw_of_morphism h hg
  obtain ⟨r,hr,hm⟩ := Instances.comp_instance h rf rg
  refine ⟨r,hr,?_⟩
  intro z
  constructor
  · intro hz
    obtain ⟨a,b,c,hab,hbc,he⟩ := (hm z).1 hz
    exact ⟨a,c,⟨b,(raw_edge h hrf a b).1 hab,(raw_edge h hrg b c).1 hbc⟩,he⟩
  · rintro ⟨a,c,⟨b,hab,hbc⟩,he⟩
    exact (hm z).2 ⟨a,b,c,(raw_edge h hrf a b).2 hab,(raw_edge h hrg b c).2 hbc,he⟩

include h in
theorem composition_exists {A B C f g : U} (hf : N.morphism A B f) (hg : N.morphism B C g) :
    UniqueWitness (fun k => N.morphism A C k ∧ N.compEquals g f k) := by
  obtain ⟨r,hr⟩ := raw_composition h hf hg
  have ff := edge_functional h hf
  have fg := edge_functional h hg
  have func : N.Functional A C (N.compositeEdge g f) := by
    refine ⟨?_,?_,?_⟩
    · rintro a c ⟨b,hab,hbc⟩
      exact ⟨(ff.1 a b hab).1,(fg.1 b c hbc).2⟩
    · intro a ha
      obtain ⟨b,hab⟩ := ff.2.1 a ha
      obtain ⟨c,hbc⟩ := fg.2.1 b (ff.1 a b hab).2
      exact ⟨c,b,hab,hbc⟩
    · rintro a c d ⟨b,hab,hbc⟩ ⟨b',hab',hb'd⟩
      have e := ff.2.2 a b b' hab hab'
      subst b'
      exact fg.2.2 b c d hbc hb'd
  obtain ⟨k,hk,he⟩ := morphism_of_raw h hf.1 hg.2.1 hr func
  exact ⟨k,⟨hk,he⟩,fun y hy => morphism_ext h hy.1 hk (fun a b => (hy.2 a b).trans (he a b).symm)⟩

theorem category_operations (h : N.Axioms) : N.categoryOperations :=
  ⟨identity_exists h,fun _ _ _ _ _ hf hg => composition_exists h hf hg⟩

include h in
theorem constant_morphism (A B c : U) (hA : N.object A) (hB : N.object B) (hc : N.mem c B) :
    ∃ g, N.morphism A B g ∧ ∀ a b, N.edge g a b ↔ N.mem a A ∧ b = c := by
  obtain ⟨r,hr,hm⟩ := Instances.constant_instance h A c
  have hraw : N.Raw r (fun a b => N.mem a A ∧ b = c) := by
    refine ⟨hr,?_⟩
    intro z
    constructor
    · intro hz
      obtain ⟨a,ha,he⟩ := (hm z).1 hz
      exact ⟨a,c,⟨ha,rfl⟩,he⟩
    · rintro ⟨a,b,⟨ha,he⟩,e⟩
      subst b
      exact (hm z).2 ⟨a,ha,e⟩
  apply morphism_of_raw h hA hB hraw
  refine ⟨?_,?_,?_⟩
  · rintro a b ⟨ha,he⟩
    exact ⟨ha,he.symm ▸ hc⟩
  · intro a ha
    exact ⟨c,ha,rfl⟩
  · rintro a b b' ⟨_,he⟩ ⟨_,he'⟩
    exact he.trans he'.symm

include h in
theorem empty_object : ∃ O, N.object O ∧ ∀ x, ¬ N.mem x O := by
  obtain ⟨O,hO,he⟩ := Instances.empty_instance h
  have hn : ∀ x, ¬ N.mem x O := fun x hx => (he x).1 hx rfl
  exact ⟨O,⟨hO,fun x hx => False.elim (hn x hx)⟩,hn⟩

include h in
theorem singleton_object (a : U) (ha : N.domain a) :
    ∃ T, N.object T ∧ ∀ x, N.mem x T ↔ x = a := by
  obtain ⟨T,hT,he⟩ := Instances.singleton_instance h a
  refine ⟨T,⟨hT,?_⟩,he⟩
  intro x hx
  have e := (he x).1 hx
  exact e.symm ▸ ha

include h in
theorem initial_of_empty {O : U} (hO : N.object O) (he : ∀ x, ¬ N.mem x O) : N.initial O := by
  refine ⟨hO,?_⟩
  intro X hX
  have hg : N.morphism O X O := by
    exact ⟨hO,hX,hO.1,fun z hz => False.elim (he z hz),fun a ha => False.elim (he a ha)⟩
  refine ⟨O,hg,?_⟩
  intro g hg'
  apply morphism_ext h hg' hg
  intro a b
  exact ⟨fun hh => False.elim (he a (edge_typed h hg' hh).1),
    fun hh => False.elim (he a (edge_typed h hg hh).1)⟩

include h in
theorem terminal_of_singleton {T c : U} (hT : N.object T) (he : ∀ x, N.mem x T ↔ x = c) :
    N.terminal T := by
  refine ⟨hT,?_⟩
  intro X hX
  obtain ⟨g,hg,hge⟩ := constant_morphism h X T c hX hT ((he c).2 rfl)
  refine ⟨g,hg,?_⟩
  intro f hf
  apply morphism_ext h hf hg
  intro a b
  rw [hge a b]
  constructor
  · intro hab
    obtain ⟨ha,hb⟩ := edge_typed h hf hab
    exact ⟨ha,(he b).1 hb⟩
  · rintro ⟨ha,hb⟩
    obtain ⟨d,hd,had,_⟩ := hf.2.2.2.2 a ha
    have ed := (he d).1 hd
    rw [hb,←ed]
    exact had

theorem nondegenerate (h : N.Axioms) : N.Nondegenerate := by
  obtain ⟨O,hO,he⟩ := empty_object h
  obtain ⟨T,hT,ht⟩ := singleton_object h O (h.f3 O hO.1)
  refine ⟨O,T,initial_of_empty h hO he,terminal_of_singleton h hT ht,?_⟩
  rintro ⟨f,hf⟩
  obtain ⟨b,hb,_,_⟩ := hf.2.2.2.2 O ((ht O).2 rfl)
  exact he b hb

end Expansion
end NFUTopos

end

section

/- NFUTopos/Products.lean -/
namespace NFUTopos
universe u
namespace Expansion
variable {U : Type u} {N : Expansion U} (h : N.Axioms)

/-- Pointwise formulation of the product universal property. -/
def Joint (N : Expansion U) (A B P p q : U) : Prop :=
  N.morphism P A p ∧ N.morphism P B q ∧
  ∀ a b, N.mem a A → N.mem b B →
    UniqueWitness (fun z => N.mem z P ∧ N.edge p z a ∧ N.edge q z b)

def PairRel (N : Expansion U) (f g p q x z : U) : Prop :=
  ∃ a b, N.edge f x a ∧ N.edge g x b ∧ N.edge p z a ∧ N.edge q z b

include h in
theorem raw_mediator {X A B P f g p q : U} (hf : N.morphism X A f)
    (hg : N.morphism X B g) (hp : N.morphism P A p) (hq : N.morphism P B q) :
    ∃ r, N.Raw r (N.PairRel f g p q) := by
  obtain ⟨rf,hrf⟩ := raw_of_morphism h hf
  obtain ⟨rg,hrg⟩ := raw_of_morphism h hg
  obtain ⟨rp,hrp⟩ := raw_of_morphism h hp
  obtain ⟨rq,hrq⟩ := raw_of_morphism h hq
  obtain ⟨r,hr,hm⟩ := Instances.mediator_instance h rf rg rp rq
  refine ⟨r,hr,?_⟩
  intro z
  constructor
  · intro hz
    obtain ⟨x,w,a,b,hf',hg',hp',hq',e⟩ := (hm z).1 hz
    exact ⟨x,w,⟨a,b,(raw_edge h hrf x a).1 hf',(raw_edge h hrg x b).1 hg',
      (raw_edge h hrp w a).1 hp',(raw_edge h hrq w b).1 hq'⟩,e⟩
  · rintro ⟨x,w,⟨a,b,hf',hg',hp',hq'⟩,e⟩
    exact (hm z).2 ⟨x,w,a,b,(raw_edge h hrf x a).2 hf',(raw_edge h hrg x b).2 hg',
      (raw_edge h hrp w a).2 hp',(raw_edge h hrq w b).2 hq',e⟩

include h in
theorem factor_pair {X A B P f g p q k : U}
    (hf : N.morphism X A f) (hg : N.morphism X B g)
    (hp : N.morphism P A p) (hq : N.morphism P B q)
    (hk : N.morphism X P k) (he : ∀ x z, N.edge k x z ↔ N.PairRel f g p q x z) :
    N.compEquals p k f ∧ N.compEquals q k g := by
  have ff := edge_functional h hf
  have fg := edge_functional h hg
  have fp := edge_functional h hp
  have fq := edge_functional h hq
  have fk := edge_functional h hk
  constructor
  · intro x a
    constructor
    · intro ha
      obtain ⟨z,hz⟩ := fk.2.1 x (ff.1 x a ha).1
      obtain ⟨a',b',hf',_,hp',_⟩ := (he x z).1 hz
      have ea := ff.2.2 x a' a hf' ha
      exact ⟨z,hz,ea ▸ hp'⟩
    · rintro ⟨z,hz,ha⟩
      obtain ⟨a',b',hf',_,hp',_⟩ := (he x z).1 hz
      exact (fp.2.2 z a' a hp' ha) ▸ hf'
  · intro x b
    constructor
    · intro hb
      obtain ⟨z,hz⟩ := fk.2.1 x (fg.1 x b hb).1
      obtain ⟨a',b',_,hg',_,hq'⟩ := (he x z).1 hz
      exact ⟨z,hz,(fg.2.2 x b' b hg' hb) ▸ hq'⟩
    · rintro ⟨z,hz,hb⟩
      obtain ⟨a',b',_,hg',_,hq'⟩ := (he x z).1 hz
      exact (fq.2.2 z b' b hq' hb) ▸ hg'

include h in
theorem joint_product {A B P p q : U} (hj : N.Joint A B P p q) : N.productCone A B P p q := by
  refine ⟨hj.1,hj.2.1,?_⟩
  intro X f g hf hg
  have ff := edge_functional h hf
  have fg := edge_functional h hg
  have fp := edge_functional h hj.1
  have fq := edge_functional h hj.2.1
  obtain ⟨r,hr⟩ := raw_mediator h hf hg hj.1 hj.2.1
  have hfun : N.Functional X P (N.PairRel f g p q) := by
    refine ⟨?_,?_,?_⟩
    · rintro x z ⟨a,b,ha,_,hp,_⟩
      exact ⟨(ff.1 x a ha).1,(fp.1 z a hp).1⟩
    · intro x hx
      obtain ⟨a,ha⟩ := ff.2.1 x hx
      obtain ⟨b,hb⟩ := fg.2.1 x hx
      obtain ⟨z,hz,_⟩ := hj.2.2 a b (ff.1 x a ha).2 (fg.1 x b hb).2
      exact ⟨z,a,b,ha,hb,hz.2.1,hz.2.2⟩
    · rintro x z w ⟨a,b,ha,hb,hp,hq⟩ ⟨a',b',ha',hb',hp',hq'⟩
      have ea := ff.2.2 x a' a ha' ha
      have eb := fg.2.2 x b' b hb' hb
      subst a'; subst b'
      obtain ⟨v,_,hu⟩ := hj.2.2 a b (ff.1 x a ha).2 (fg.1 x b hb).2
      exact (hu z ⟨(fp.1 z a hp).1,hp,hq⟩).trans (hu w ⟨(fp.1 w a hp').1,hp',hq'⟩).symm
  obtain ⟨k,hk,he⟩ := morphism_of_raw h hf.1 hj.1.1 hr hfun
  have hfac := factor_pair h hf hg hj.1 hj.2.1 hk he
  refine ⟨k,⟨hk,hfac.1,hfac.2⟩,?_⟩
  intro k' hk'
  have hfk := edge_functional h hk
  have hfk' := edge_functional h hk'.1
  apply morphism_ext h hk'.1 hk
  intro x z
  constructor
  · intro hz
    obtain ⟨a,ha⟩ := fp.2.1 z (hfk'.1 x z hz).2
    obtain ⟨b,hb⟩ := fq.2.1 z (hfk'.1 x z hz).2
    exact (he x z).2 ⟨a,b,(hk'.2.1 x a).2 ⟨z,hz,ha⟩,
      (hk'.2.2 x b).2 ⟨z,hz,hb⟩,ha,hb⟩
  · intro hz
    obtain ⟨w,hw⟩ := hfk'.2.1 x (hfk.1 x z hz).1
    obtain ⟨a,ha⟩ := fp.2.1 w (hfk'.1 x w hw).2
    obtain ⟨b,hb⟩ := fq.2.1 w (hfk'.1 x w hw).2
    have hw' := (he x w).2 ⟨a,b,(hk'.2.1 x a).2 ⟨w,hw,ha⟩,
      (hk'.2.2 x b).2 ⟨w,hw,hb⟩,ha,hb⟩
    exact (hfk.2.2 x w z hw' hz) ▸ hw

include h in
theorem cone_joint {A B P p q : U} (hc : N.productCone A B P p q) : N.Joint A B P p q := by
  refine ⟨hc.1,hc.2.1,?_⟩
  intro a b ha hb
  obtain ⟨o,ho,_⟩ := empty_object h
  obtain ⟨T,hT,ht⟩ := singleton_object h o (h.f3 o ho.1)
  have hot := (ht o).2 rfl
  obtain ⟨f,hf,fe⟩ := constant_morphism h T A a hT hc.1.2.1 ha
  obtain ⟨g,hg,ge⟩ := constant_morphism h T B b hT hc.2.1.2.1 hb
  obtain ⟨k,hk,hu⟩ := hc.2.2 T f g hf hg
  have fk := edge_functional h hk.1
  obtain ⟨z,hz⟩ := fk.2.1 o hot
  obtain ⟨z',hz',hp⟩ := (hk.2.1 o a).1 ((fe o a).2 ⟨hot,rfl⟩)
  obtain ⟨z'',hz'',hq⟩ := (hk.2.2 o b).1 ((ge o b).2 ⟨hot,rfl⟩)
  have ep := fk.2.2 o z' z hz' hz
  have eq := fk.2.2 o z'' z hz'' hz
  refine ⟨z,⟨(fk.1 o z hz).2,ep ▸ hp,eq ▸ hq⟩,?_⟩
  intro w hw
  obtain ⟨l,hl,le⟩ := constant_morphism h T P w hT hc.1.1 hw.1
  have hlp : N.compEquals p l f := by
    intro x y
    rw [fe x y]
    constructor
    · rintro ⟨hx,ey⟩
      exact ⟨w,(le x w).2 ⟨hx,rfl⟩,ey.symm ▸ hw.2.1⟩
    · rintro ⟨v,hv,hp'⟩
      obtain ⟨hx,ev⟩ := (le x v).1 hv
      subst v
      exact ⟨hx,(edge_functional h hc.1).2.2 w y a hp' hw.2.1⟩
  have hlq : N.compEquals q l g := by
    intro x y
    rw [ge x y]
    constructor
    · rintro ⟨hx,ey⟩
      exact ⟨w,(le x w).2 ⟨hx,rfl⟩,ey.symm ▸ hw.2.2⟩
    · rintro ⟨v,hv,hq'⟩
      obtain ⟨hx,ev⟩ := (le x v).1 hv
      subst v
      exact ⟨hx,(edge_functional h hc.2.1).2.2 w y b hq' hw.2.2⟩
  have el := hu l ⟨hl,hlp,hlq⟩
  have hwk := (le o w).2 ⟨hot,rfl⟩
  rw [el] at hwk
  exact fk.2.2 o w z hwk hz

include h in
/-- Internal coded product and explicit projections. -/
theorem products_and_joint (A B : U) (hA : N.object A) (hB : N.object B) :
    ∃ P p q, N.product A B P ∧ N.Joint A B P p q := by
  obtain ⟨lA,hlA⟩ := lf_raw h A hA
  obtain ⟨lB,hlB⟩ := lf_raw h B hB
  let R : U → U → U → Prop := fun a b z => ∃ u v,
    N.mem (N.pair a u) lA ∧ N.mem (N.pair b v) lB ∧ z = N.pair u v
  have typed : ∀ a b z, R a b z → N.mem a A ∧ N.mem b B := by
    rintro a b z ⟨u,v,hu,hv,_⟩
    exact ⟨((raw_edge h hlA a u).1 hu).1,((raw_edge h hlB b v).1 hv).1⟩
  have existsR : ∀ a b, N.mem a A → N.mem b B → ∃ z, R a b z := by
    intro a b ha hb
    obtain ⟨u,hu⟩ := hA.2 a ha
    obtain ⟨v,hv⟩ := hB.2 b hb
    exact ⟨N.pair u v,u,v,(raw_edge h hlA a u).2 ⟨ha,hu⟩,
      (raw_edge h hlB b v).2 ⟨hb,hv⟩,rfl⟩
  have forward : ∀ a b z w, R a b z → R a b w → z = w := by
    rintro a b z w ⟨u,v,hu,hv,ez⟩ ⟨u',v',hu',hv',ew⟩
    have eu := (h.f1 a u a u' ((raw_edge h hlA a u).1 hu).2 ((raw_edge h hlA a u').1 hu').2).1 rfl
    have ev := (h.f1 b v b v' ((raw_edge h hlB b v).1 hv).2 ((raw_edge h hlB b v').1 hv').2).1 rfl
    exact ez.trans ((show N.pair u v = N.pair u' v' by rw [eu,ev]).trans ew.symm)
  have backward : ∀ a b c d z, R a b z → R c d z → a = c ∧ b = d := by
    rintro a b c d z ⟨u,v,hu,hv,ez⟩ ⟨u',v',hu',hv',ew⟩
    obtain ⟨eu,ev⟩ := h.base.pair_injective _ _ _ _ (ez.symm.trans ew)
    exact ⟨(h.f1 a u c u' ((raw_edge h hlA a u).1 hu).2 ((raw_edge h hlA c u').1 hu').2).2 eu,
      (h.f1 b v d v' ((raw_edge h hlB b v).1 hv).2 ((raw_edge h hlB d v').1 hv').2).2 ev⟩
  obtain ⟨P,hP,hm⟩ := Instances.prod_instance h lA lB
  have pm : ∀ z, N.mem z P ↔ ∃ a b, R a b z := by
    intro z
    exact hm z
  have hprod : N.product A B P := by
    refine ⟨hP,?_⟩
    intro z
    constructor
    · intro hz
      obtain ⟨a,b,u,v,hu,hv,e⟩ := (pm z).1 hz
      obtain ⟨ha,hu'⟩ := (raw_edge h hlA a u).1 hu
      obtain ⟨hb,hv'⟩ := (raw_edge h hlB b v).1 hv
      exact ⟨a,b,u,v,ha,hb,hu',hv',e⟩
    · rintro ⟨a,b,u,v,ha,hb,hu,hv,e⟩
      exact (pm z).2 ⟨a,b,u,v,(raw_edge h hlA a u).2 ⟨ha,hu⟩,
        (raw_edge h hlB b v).2 ⟨hb,hv⟩,e⟩
  have hobj := coded_product_object h hprod
  obtain ⟨rf,hrf,mf⟩ := Instances.fst_instance h lA lB
  obtain ⟨rs,hrs,ms⟩ := Instances.snd_instance h lA lB
  let L : U → U → Prop := fun z a => ∃ b, R a b z
  let K : U → U → Prop := fun z b => ∃ a, R a b z
  have rawf : N.Raw rf L := by
    refine ⟨hrf,?_⟩
    intro z
    constructor
    · intro hz
      obtain ⟨a,b,u,v,hu,hv,e⟩ := (mf z).1 hz
      exact ⟨N.pair u v,a,⟨b,u,v,hu,hv,rfl⟩,e⟩
    · rintro ⟨w,a,⟨b,u,v,hu,hv,ew⟩,e⟩
      exact (mf z).2 ⟨a,b,u,v,hu,hv,e.trans (congrArg (fun t => N.pair t a) ew)⟩
  have raws : N.Raw rs K := by
    refine ⟨hrs,?_⟩
    intro z
    constructor
    · intro hz
      obtain ⟨a,b,u,v,hu,hv,e⟩ := (ms z).1 hz
      exact ⟨N.pair u v,b,⟨a,u,v,hu,hv,rfl⟩,e⟩
    · rintro ⟨w,b,⟨a,u,v,hu,hv,ew⟩,e⟩
      exact (ms z).2 ⟨a,b,u,v,hu,hv,e.trans (congrArg (fun t => N.pair t b) ew)⟩
  have funcf : N.Functional P A L := by
    refine ⟨?_,?_,?_⟩
    · rintro z a ⟨b,hr⟩
      exact ⟨(pm z).2 ⟨a,b,hr⟩,(typed a b z hr).1⟩
    · intro z hz
      obtain ⟨a,b,hr⟩ := (pm z).1 hz
      exact ⟨a,b,hr⟩
    · rintro z a c ⟨b,hr⟩ ⟨d,hr'⟩
      exact (backward a b c d z hr hr').1
  have funcs : N.Functional P B K := by
    refine ⟨?_,?_,?_⟩
    · rintro z b ⟨a,hr⟩
      exact ⟨(pm z).2 ⟨a,b,hr⟩,(typed a b z hr).2⟩
    · intro z hz
      obtain ⟨a,b,hr⟩ := (pm z).1 hz
      exact ⟨b,a,hr⟩
    · rintro z b d ⟨a,hr⟩ ⟨c,hr'⟩
      exact (backward a b c d z hr hr').2
  obtain ⟨p,hp,ep⟩ := morphism_of_raw h hobj hA rawf funcf
  obtain ⟨q,hq,eq⟩ := morphism_of_raw h hobj hB raws funcs
  refine ⟨P,p,q,hprod,hp,hq,?_⟩
  intro a b ha hb
  obtain ⟨z,hz⟩ := existsR a b ha hb
  refine ⟨z,⟨(pm z).2 ⟨a,b,hz⟩,(ep z a).2 ⟨b,hz⟩,(eq z b).2 ⟨a,hz⟩⟩,?_⟩
  intro w hw
  obtain ⟨b',hb'⟩ := (ep w a).1 hw.2.1
  obtain ⟨a',ha'⟩ := (eq w b).1 hw.2.2
  have e := (backward a b' a' b w hb' ha').2
  subst b'
  exact forward a b w z hb' hz

include h in
theorem products_from_axioms : N.products := by
  intro A B hA hB
  obtain ⟨P,p,q,hprod,_⟩ := products_and_joint h A B hA hB
  exact ⟨P,hprod⟩

include h in
theorem product_cones : ∀ A B, N.object A → N.object B → ∃ P p q, N.productCone A B P p q := by
  intro A B hA hB
  obtain ⟨P,p,q,_,hj⟩ := products_and_joint h A B hA hB
  exact ⟨P,p,q,joint_product h hj⟩
end Expansion
end NFUTopos

end

section

/- NFUTopos/Limits.lean -/
namespace NFUTopos
universe u
namespace Expansion
variable {U : Type u} {N : Expansion U} (h : N.Axioms)

theorem subobject_closed (_h : N.Axioms) {A E : U} (hA : N.object A) (hE : N.isSet E)
    (he : ∀ x, N.mem x E → N.mem x A) : N.object E :=
  ⟨hE,fun x hx => hA.2 x (he x hx)⟩

include h in
theorem morphism_pointwise {A B f g : U} (hf : N.morphism A B f) (hg : N.morphism A B g)
    (hh : ∀ a b c, N.edge f a b → N.edge g a c → b = c) : f = g := by
  have ff := edge_functional h hf
  have fg := edge_functional h hg
  apply morphism_ext h hf hg
  intro a b
  constructor
  · intro hb
    obtain ⟨c,hc⟩ := fg.2.1 a (ff.1 a b hb).1
    exact (hh a b c hb hc).symm ▸ hc
  · intro hb
    obtain ⟨c,hc⟩ := ff.2.1 a (fg.1 a b hb).1
    exact (hh a c b hc hb) ▸ hc

include h in
theorem restrict_codomain {X A E f : U} (hf : N.morphism X A f) (hE : N.object E)
    (hh : ∀ x a, N.edge f x a → N.mem a E) :
    ∃ g, N.morphism X E g ∧ ∀ x a, N.edge g x a ↔ N.edge f x a := by
  obtain ⟨r,hr⟩ := raw_of_morphism h hf
  have ff := edge_functional h hf
  exact morphism_of_raw h hf.1 hE hr
    ⟨fun x a ha => ⟨(ff.1 x a ha).1,hh x a ha⟩,ff.2.1,ff.2.2⟩

include h in
theorem equalizer_cones : ∀ A B f g, N.morphism A B f → N.morphism A B g →
    ∃ E e, N.equalizerCone A B f g E e := by
  intro A B f g hf hg
  obtain ⟨rf,hrf⟩ := raw_of_morphism h hf
  obtain ⟨rg,hrg⟩ := raw_of_morphism h hg
  obtain ⟨E,hE,he⟩ := Instances.equalizer_instance h A rf rg
  have eMem : ∀ x, N.mem x E ↔ N.mem x A ∧ ∃ b, N.edge f x b ∧ N.edge g x b := by
    intro x
    rw [he x]
    simp only [raw_edge h hrf,raw_edge h hrg]
  have eObj := subobject_closed h hf.1 hE (fun x hx => ((eMem x).1 hx).1)
  obtain ⟨e,hei,ee⟩ := inclusion h E A eObj hf.1 (fun x hx => ((eMem x).1 hx).1)
  refine ⟨E,e,hei,?_,?_⟩
  · intro x y
    constructor
    · rintro ⟨a,hxa,hay⟩
      obtain ⟨hx,ea⟩ := (ee x a).1 hxa
      subst a
      obtain ⟨b,hfb,hgb⟩ := ((eMem x).1 hx).2
      have eb := (edge_functional h hf).2.2 x b y hfb hay
      exact ⟨x,hxa,eb ▸ hgb⟩
    · rintro ⟨a,hxa,hay⟩
      obtain ⟨hx,ea⟩ := (ee x a).1 hxa
      subst a
      obtain ⟨b,hfb,hgb⟩ := ((eMem x).1 hx).2
      have eb := (edge_functional h hg).2.2 x b y hgb hay
      exact ⟨x,hxa,eb ▸ hfb⟩
  · intro X k hk hc
    have rangeE : ∀ x a, N.edge k x a → N.mem a E := by
      intro x a ha
      obtain ⟨b,hb⟩ := (edge_functional h hf).2.1 a (edge_typed h hk ha).2
      obtain ⟨a',ha',hb'⟩ := (hc x b).1 ⟨a,ha,hb⟩
      have ea := (edge_functional h hk).2.2 x a' a ha' ha
      exact (eMem a).2 ⟨(edge_typed h hk ha).2,b,hb,ea ▸ hb'⟩
    obtain ⟨u,hu,hue⟩ := restrict_codomain h hk eObj rangeE
    have hfac : N.compEquals e u k := by
      intro x a
      constructor
      · intro ha
        exact ⟨a,(hue x a).2 ha,(ee a a).2 ⟨rangeE x a ha,rfl⟩⟩
      · rintro ⟨a',ha',haa⟩
        have ea := ((ee a' a).1 haa).2
        exact ea ▸ (hue x a').1 ha'
    refine ⟨u,⟨hu,hfac⟩,?_⟩
    intro u' hu'
    apply morphism_pointwise h hu'.1 hu
    intro x a b ha hb
    have haE := (edge_typed h hu'.1 ha).2
    have hka := (hu'.2 x a).2 ⟨a,ha,(ee a a).2 ⟨haE,rfl⟩⟩
    exact (edge_functional h hk).2.2 x a b hka ((hue x b).1 hb)

def InjectiveEdges (N : Expansion U) (m : U) : Prop :=
  ∀ x y a, N.edge m x a → N.edge m y a → x = y

include h in
theorem monic_of_injective {B A m : U} (hm : N.morphism B A m)
    (hi : N.InjectiveEdges m) : N.monic B A m := by
  refine ⟨hm,?_⟩
  intro X f g hf hg hc
  apply morphism_pointwise h hf hg
  intro x b c hb hc'
  obtain ⟨a,ha⟩ := (edge_functional h hm).2.1 b (edge_typed h hf hb).2
  obtain ⟨c',hc'',ha'⟩ := (hc x a).1 ⟨b,hb,ha⟩
  have ec := (edge_functional h hg).2.2 x c' c hc'' hc'
  exact hi b c a ha (ec ▸ ha')

include h in
theorem injective_of_monic {B A m : U} (hm : N.monic B A m) : N.InjectiveEdges m := by
  intro b c a hb hc
  obtain ⟨o,ho,_⟩ := empty_object h
  obtain ⟨T,hT,ht⟩ := singleton_object h o (h.f3 o ho.1)
  obtain ⟨f,hf,fe⟩ := constant_morphism h T B b hT hm.1.1 (edge_typed h hm.1 hb).1
  obtain ⟨g,hg,ge⟩ := constant_morphism h T B c hT hm.1.1 (edge_typed h hm.1 hc).1
  have hcomm : N.commutes m f m g := by
    intro x z
    constructor
    · rintro ⟨b',hb',hz⟩
      obtain ⟨hx,eb⟩ := (fe x b').1 hb'
      subst b'
      have ez := (edge_functional h hm.1).2.2 b z a hz hb
      exact ⟨c,(ge x c).2 ⟨hx,rfl⟩,ez.symm ▸ hc⟩
    · rintro ⟨c',hc',hz⟩
      obtain ⟨hx,ec⟩ := (ge x c').1 hc'
      subst c'
      have ez := (edge_functional h hm.1).2.2 c z a hz hc
      exact ⟨b,(fe x b).2 ⟨hx,rfl⟩,ez.symm ▸ hb⟩
  have e := hm.2 T f g hf hg hcomm
  have hfb := (fe o b).2 ⟨(ht o).2 rfl,rfl⟩
  rw [e] at hfb
  exact ((ge o b).1 hfb).2

include h in
theorem raw_inverse_image {X A B f m : U} (hf : N.morphism X A f) (hm : N.morphism B A m) :
    ∃ r, N.Raw r (fun x b => ∃ a, N.edge f x a ∧ N.edge m b a) := by
  obtain ⟨rf,hrf⟩ := raw_of_morphism h hf
  obtain ⟨rm,hrm⟩ := raw_of_morphism h hm
  obtain ⟨r,hr,he⟩ := Instances.inverse_image_instance h rf rm
  refine ⟨r,hr,?_⟩
  intro z
  constructor
  · intro hz
    obtain ⟨x,b,a,hf',hm',e⟩ := (he z).1 hz
    exact ⟨x,b,⟨a,(raw_edge h hrf x a).1 hf',(raw_edge h hrm b a).1 hm'⟩,e⟩
  · rintro ⟨x,b,⟨a,hf',hm'⟩,e⟩
    exact (he z).2 ⟨x,b,a,(raw_edge h hrf x a).2 hf',(raw_edge h hrm b a).2 hm',e⟩

include h in
theorem factor_monic_image {X A B f m : U} (hf : N.morphism X A f) (hm : N.monic B A m)
    (hrange : ∀ x a, N.edge f x a → ∃ b, N.edge m b a) :
    UniqueWitness (fun g => N.morphism X B g ∧ N.compEquals m g f) := by
  obtain ⟨r,hr⟩ := raw_inverse_image h hf hm.1
  have hi := injective_of_monic h hm
  have hfun : N.Functional X B (fun x b => ∃ a, N.edge f x a ∧ N.edge m b a) := by
    refine ⟨?_,?_,?_⟩
    · rintro x b ⟨a,ha,hb⟩
      exact ⟨(edge_typed h hf ha).1,(edge_typed h hm.1 hb).1⟩
    · intro x hx
      obtain ⟨a,ha⟩ := (edge_functional h hf).2.1 x hx
      obtain ⟨b,hb⟩ := hrange x a ha
      exact ⟨b,a,ha,hb⟩
    · rintro x b c ⟨a,ha,hb⟩ ⟨a',ha',hc⟩
      have e := (edge_functional h hf).2.2 x a' a ha' ha
      exact hi b c a hb (e ▸ hc)
  obtain ⟨g,hg,he⟩ := morphism_of_raw h hf.1 hm.1.1 hr hfun
  have hfac : N.compEquals m g f := by
    intro x a
    constructor
    · intro ha
      obtain ⟨b,hb⟩ := hrange x a ha
      exact ⟨b,(he x b).2 ⟨a,ha,hb⟩,hb⟩
    · rintro ⟨b,hb,ha⟩
      obtain ⟨a',ha',hm'⟩ := (he x b).1 hb
      exact ((edge_functional h hm.1).2.2 b a' a hm' ha) ▸ ha'
  refine ⟨g,⟨hg,hfac⟩,?_⟩
  intro g' hg'
  apply hm.2 X g' g hg'.1 hg
  intro x a
  exact (hg'.2 x a).symm.trans (hfac x a)
end Expansion
end NFUTopos

end

section

/- NFUTopos/Classifier.lean -/
namespace NFUTopos
universe u
namespace Expansion
variable {U : Type u} {N : Expansion U} (h : N.Axioms)

def Image (N : Expansion U) (m a : U) : Prop := ∃ b, N.edge m b a

def CharRel (N : Expansion U) (A m yes no a v : U) : Prop :=
  N.mem a A ∧ ((N.Image m a ∧ v = yes) ∨ (¬ N.Image m a ∧ v = no))

include h in
theorem characteristic_map {A B m Omega yes no : U} (hm : N.morphism B A m)
    (hOmega : N.object Omega) (hy : N.mem yes Omega) (hn : N.mem no Omega) :
    ∃ chi, N.morphism A Omega chi ∧ ∀ a v, N.edge chi a v ↔ N.CharRel A m yes no a v := by
  classical
  obtain ⟨rm,hrm⟩ := raw_of_morphism h hm
  obtain ⟨r,hr,he⟩ := Instances.characteristic_instance h A rm yes no
  have raw : N.Raw r (N.CharRel A m yes no) := by
    refine ⟨hr,?_⟩
    intro z
    rw [he z]
    simp only [raw_edge h hrm]
    constructor
    · rintro ⟨a,ha,hh⟩
      rcases hh with ⟨hi,e⟩ | ⟨hi,e⟩
      · exact ⟨a,yes,⟨ha,Or.inl ⟨hi,rfl⟩⟩,e⟩
      · exact ⟨a,no,⟨ha,Or.inr ⟨hi,rfl⟩⟩,e⟩
    · rintro ⟨a,v,⟨ha,hh⟩,e⟩
      rcases hh with ⟨hi,ev⟩ | ⟨hi,ev⟩
      · exact ⟨a,ha,Or.inl ⟨hi,e.trans (congrArg (N.pair a) ev)⟩⟩
      · exact ⟨a,ha,Or.inr ⟨hi,e.trans (congrArg (N.pair a) ev)⟩⟩
  apply morphism_of_raw h hm.2.1 hOmega raw
  refine ⟨?_,?_,?_⟩
  · rintro a v ⟨ha,hh⟩
    rcases hh with ⟨_,e⟩ | ⟨_,e⟩
    · exact ⟨ha,e.symm ▸ hy⟩
    · exact ⟨ha,e.symm ▸ hn⟩
  · intro a ha
    by_cases hi : N.Image m a
    · exact ⟨yes,ha,Or.inl ⟨hi,rfl⟩⟩
    · exact ⟨no,ha,Or.inr ⟨hi,rfl⟩⟩
  · rintro a v w ⟨_,hv⟩ ⟨_,hw⟩
    rcases hv with ⟨hi,ev⟩ | ⟨hi,ev⟩ <;> rcases hw with ⟨hi',ew⟩ | ⟨hi',ew⟩
    · exact ev.trans ew.symm
    · exact False.elim (hi' hi)
    · exact False.elim (hi hi')
    · exact ev.trans ew.symm

include h in
/-- The usual pullback property for a characteristic map. -/
theorem characteristic_pullback {A B m T Omega truth chi bang c yes : U}
    (hm : N.monic B A m) (hT : N.terminal T) (ht : ∀ x, N.mem x T ↔ x = c)
    (htruth : N.morphism T Omega truth)
    (et : ∀ x v, N.edge truth x v ↔ N.mem x T ∧ v = yes)
    (hchi : N.morphism A Omega chi) (echi : ∀ a, N.edge chi a yes ↔ N.Image m a)
    (hbang : N.morphism B T bang) : N.pullbackCone A T Omega chi truth B m bang := by
  refine ⟨hm.1,hbang,?_,?_⟩
  · intro x v
    constructor
    · rintro ⟨a,ha,hv⟩
      have hv' := (echi a).2 ⟨x,ha⟩
      have ev := (edge_functional h hchi).2.2 a v yes hv hv'
      obtain ⟨t,ht'⟩ := (edge_functional h hbang).2.1 x (edge_typed h hm.1 ha).1
      exact ⟨t,ht',(et t v).2 ⟨(edge_typed h hbang ht').2,ev⟩⟩
    · rintro ⟨t,ht',hv⟩
      obtain ⟨a,ha⟩ := (edge_functional h hm.1).2.1 x (edge_typed h hbang ht').1
      exact ⟨a,ha,((et t v).1 hv).2.symm ▸ (echi a).2 ⟨x,ha⟩⟩
  · intro X a b ha hb hc
    have hrange : ∀ x y, N.edge a x y → ∃ z, N.edge m z y := by
      intro x y hxy
      obtain ⟨t,ht'⟩ := (edge_functional h hb).2.1 x (edge_typed h ha hxy).1
      have htYes := (et t yes).2 ⟨(edge_typed h hb ht').2,rfl⟩
      obtain ⟨y',hy',hyes⟩ := (hc x yes).2 ⟨t,ht',htYes⟩
      have e := (edge_functional h ha).2.2 x y' y hy' hxy
      exact (echi y).1 (e ▸ hyes)
    obtain ⟨g,hg,hu⟩ := factor_monic_image h ha hm hrange
    obtain ⟨b',hb',_⟩ := composition_exists h hg.1 hbang
    have same : b' = b := by
      obtain ⟨k,hk,huniq⟩ := hT.2 X ha.1
      exact (huniq b' hb'.1).trans (huniq b hb).symm
    refine ⟨g,⟨hg.1,hg.2,?_⟩,?_⟩
    · simpa only [same] using hb'.2
    · intro k hk
      exact hu k ⟨hk.1,hk.2.1⟩

include h in
/-- Conversely, a characteristic pullback determines the truth fiber. -/
theorem truth_fiber_of_pullback {A B m T Omega truth chi bang c yes : U}
    (hm : N.morphism B A m) (hT : N.terminal T) (ht : ∀ x, N.mem x T ↔ x = c)
    (htruth : N.morphism T Omega truth)
    (et : ∀ x v, N.edge truth x v ↔ N.mem x T ∧ v = yes)
    (hchi : N.morphism A Omega chi)
    (hp : N.pullbackCone A T Omega chi truth B m bang) :
    ∀ a, N.edge chi a yes ↔ N.Image m a := by
  intro a
  constructor
  · intro hy
    have ha := (edge_typed h hchi hy).1
    obtain ⟨f,hf,fe⟩ := constant_morphism h T A a hT.1 hchi.1 ha
    obtain ⟨g,hg,ge⟩ := constant_morphism h T T c hT.1 hT.1 ((ht c).2 rfl)
    have hc : N.commutes chi f truth g := by
      intro x v
      constructor
      · rintro ⟨a',ha',hv⟩
        obtain ⟨hx,ea⟩ := (fe x a').1 ha'
        subst a'
        have ev := (edge_functional h hchi).2.2 a v yes hv hy
        exact ⟨c,(ge x c).2 ⟨hx,rfl⟩,(et c v).2 ⟨(ht c).2 rfl,ev⟩⟩
      · rintro ⟨c',hc',hv⟩
        obtain ⟨hx,ec⟩ := (ge x c').1 hc'
        have ev := ((et c' v).1 hv).2
        exact ⟨a,(fe x a).2 ⟨hx,rfl⟩,ev.symm ▸ hy⟩
    obtain ⟨k,hk,_⟩ := hp.2.2.2 T f g hf hg hc
    obtain ⟨b,_,hb⟩ := (hk.2.1 c a).1 ((fe c a).2 ⟨(ht c).2 rfl,rfl⟩)
    exact ⟨b,hb⟩
  · rintro ⟨b,hb⟩
    obtain ⟨t,ht'⟩ := (edge_functional h hp.2.1).2.1 b (edge_typed h hm hb).1
    have hv := (et t yes).2 ⟨(edge_typed h hp.2.1 ht').2,rfl⟩
    obtain ⟨a',ha',hy⟩ := (hp.2.2.1 b yes).2 ⟨t,ht',hv⟩
    exact ((edge_functional h hm).2.2 b a' a ha' hb) ▸ hy

include h in
theorem classifier_exists : ∃ T Omega truth, N.classifier T Omega truth := by
  classical
  obtain ⟨o,ho,oe⟩ := empty_object h
  obtain ⟨T,hT,te⟩ := singleton_object h o (h.f3 o ho.1)
  have hterm := terminal_of_singleton h hT te
  have distinct : T ≠ o := by
    intro e
    exact oe o (e ▸ (te o).2 rfl)
  obtain ⟨Omega,hOm,om⟩ := Instances.two_instance h T o
  have hOmega : N.object Omega := by
    refine ⟨hOm,?_⟩
    intro x hx
    rcases (om x).1 hx with e | e
    · exact e.symm ▸ h.f3 T hT.1
    · exact e.symm ▸ h.f3 o ho.1
  obtain ⟨truth,htruth,et⟩ := constant_morphism h T Omega T hT hOmega ((om T).2 (Or.inl rfl))
  refine ⟨T,Omega,truth,hterm,htruth,?_⟩
  intro B A m hm
  obtain ⟨chi,hchi,ec⟩ := characteristic_map h hm.1 hOmega ((om T).2 (Or.inl rfl)) ((om o).2 (Or.inr rfl))
  have ecYes : ∀ a, N.edge chi a T ↔ N.Image m a := by
    intro a
    constructor
    · intro ha
      rcases ((ec a T).1 ha).2 with ⟨hi,_⟩ | ⟨_,e⟩
      · exact hi
      · exact False.elim (distinct e)
    · rintro ⟨b,hb⟩
      exact (ec a T).2 ⟨(edge_typed h hm.1 hb).2,Or.inl ⟨⟨b,hb⟩,rfl⟩⟩
  obtain ⟨bang,hbang,_⟩ := hterm.2 B hm.1.1
  have hp := characteristic_pullback h hm hterm te htruth et hchi ecYes hbang
  refine ⟨chi,⟨hchi,bang,hbang,hp⟩,?_⟩
  rintro chi' ⟨hc',bang',hb',hp'⟩
  have eYes := truth_fiber_of_pullback h hm.1 hterm te htruth et hc' hp'
  apply morphism_pointwise h hc' hchi
  intro a v w hv hw
  by_cases hi : N.Image m a
  · have hv' := (eYes a).2 hi
    have hw' := (ecYes a).2 hi
    exact ((edge_functional h hc').2.2 a v T hv hv').trans ((edge_functional h hchi).2.2 a w T hw hw').symm
  · have ev : v = o := by
      rcases (om v).1 (edge_typed h hc' hv).2 with e | e
      · exact False.elim (hi ((eYes a).1 (e ▸ hv)))
      · exact e
    have ew : w = o := by
      rcases (om w).1 (edge_typed h hchi hw).2 with e | e
      · exact False.elim (hi ((ecYes a).1 (e ▸ hw)))
      · exact e
    exact ev.trans ew.symm
end Expansion
end NFUTopos

end

section

/- NFUTopos/Exponentials.lean -/
namespace NFUTopos
universe u
namespace Expansion
variable {U : Type u} {N : Expansion U} (h : N.Axioms)

def Row (N : Expansion U) (p q R e a b : U) : Prop :=
  ∃ z, N.edge p z a ∧ N.edge q z b ∧ N.mem (N.pair e z) R

def GoodRow (N : Expansion U) (A B p q R e : U) : Prop :=
  ∀ a, N.mem a A → ∃ b, N.mem b B ∧ N.Row p q R e a b ∧
    ∀ c, N.mem c B ∧ N.Row p q R e a c → c = b

def Section (N : Expansion U) (p q r s f x z : U) : Prop :=
  ∃ a b w, N.edge p z a ∧ N.edge q z b ∧ N.edge r w x ∧
    N.edge s w a ∧ N.edge f w b

def CurryRel (N : Expansion U) (X E P p q r s f R x e : U) : Prop :=
  N.mem x X ∧ N.mem e E ∧ ∀ z, N.mem z P →
    (N.mem (N.pair e z) R ↔ N.Section p q r s f x z)

def EvalRel (N : Expansion U) (r s p q R w b : U) : Prop :=
  ∃ e a, N.edge r w e ∧ N.edge s w a ∧ N.Row p q R e a b

include h in
theorem good_rows {A B P p q : U} (hp : N.Joint A B P p q) (E0 R : U) :
    ∃ E, N.isSet E ∧ ∀ e, N.mem e E ↔ N.mem e E0 ∧ N.GoodRow A B p q R e := by
  obtain ⟨rp,hrp⟩ := raw_of_morphism h hp.1
  obtain ⟨rq,hrq⟩ := raw_of_morphism h hp.2.1
  obtain ⟨E,hE,he⟩ := Instances.functional_instance h A B E0 rp rq R
  refine ⟨E,hE,?_⟩
  intro e
  simpa only [raw_edge h hrp,raw_edge h hrq,GoodRow,Row] using he e

include h in
theorem section_exists {A B P p q X Q r s f : U} (hp : N.Joint A B P p q)
    (hq : N.Joint X A Q r s) (hf : N.morphism Q B f) (x : U) :
    ∃ S, N.isSet S ∧ ∀ z, N.mem z S ↔ N.mem z P ∧ N.Section p q r s f x z := by
  obtain ⟨rp,hrp⟩ := raw_of_morphism h hp.1
  obtain ⟨rq,hrq⟩ := raw_of_morphism h hp.2.1
  obtain ⟨rr,hrr⟩ := raw_of_morphism h hq.1
  obtain ⟨rs,hrs⟩ := raw_of_morphism h hq.2.1
  obtain ⟨rf,hrf⟩ := raw_of_morphism h hf
  obtain ⟨S,hS,he⟩ := Instances.section_instance h P rp rq rr rs rf x
  refine ⟨S,hS,?_⟩
  intro z
  simpa only [raw_edge h hrp,raw_edge h hrq,raw_edge h hrr,raw_edge h hrs,
    raw_edge h hrf,Section] using he z

include h in
theorem section_row {A B P p q X Q r s f R x e : U}
    (hp : N.Joint A B P p q) (hq : N.Joint X A Q r s) (hf : N.morphism Q B f)
    (he : ∀ z, N.mem z P → (N.mem (N.pair e z) R ↔ N.Section p q r s f x z)) :
    ∀ a b, N.Row p q R e a b ↔ ∃ w, N.edge r w x ∧ N.edge s w a ∧ N.edge f w b := by
  intro a b
  constructor
  · rintro ⟨z,hp',hq',hm⟩
    obtain ⟨a',b',w,hpa',hqb',hr,hs,hf'⟩ := (he z (edge_typed h hp.1 hp').1).1 hm
    have ea := (edge_functional h hp.1).2.2 z a' a hpa' hp'
    have eb := (edge_functional h hp.2.1).2.2 z b' b hqb' hq'
    exact ⟨w,hr,ea ▸ hs,eb ▸ hf'⟩
  · rintro ⟨w,hr,hs,hf'⟩
    obtain ⟨z,hz,_⟩ := hp.2.2 a b (edge_typed h hq.2.1 hs).2 (edge_typed h hf hf').2
    exact ⟨z,hz.2.1,hz.2.2,(he z hz.1).2 ⟨a,b,w,hz.2.1,hz.2.2,hr,hs,hf'⟩⟩

include h in
theorem section_good {A B P p q X Q r s f R x e : U}
    (hp : N.Joint A B P p q) (hq : N.Joint X A Q r s) (hf : N.morphism Q B f)
    (hx : N.mem x X)
    (he : ∀ z, N.mem z P → (N.mem (N.pair e z) R ↔ N.Section p q r s f x z)) :
    N.GoodRow A B p q R e := by
  have er := section_row h hp hq hf he
  intro a ha
  obtain ⟨w,hw,uw⟩ := hq.2.2 x a hx ha
  obtain ⟨b,hb⟩ := (edge_functional h hf).2.1 w hw.1
  refine ⟨b,(edge_typed h hf hb).2,(er a b).2 ⟨w,hw.2.1,hw.2.2,hb⟩,?_⟩
  rintro c ⟨_,hc⟩
  obtain ⟨w',hr',hs',hf'⟩ := (er a c).1 hc
  have ew := uw w' ⟨(edge_typed h hq.1 hr').1,hr',hs'⟩
  exact (edge_functional h hf).2.2 w c b (ew ▸ hf') hb

include h in
theorem evaluation_map {A B P p q R E Q r s : U}
    (hp : N.Joint A B P p q) (hq : N.Joint E A Q r s)
    (he : ∀ e, N.mem e E → N.GoodRow A B p q R e) :
    ∃ ev, N.morphism Q B ev ∧ ∀ w b, N.edge ev w b ↔ N.EvalRel r s p q R w b := by
  obtain ⟨rr,hrr⟩ := raw_of_morphism h hq.1
  obtain ⟨rs,hrs⟩ := raw_of_morphism h hq.2.1
  obtain ⟨rp,hrp⟩ := raw_of_morphism h hp.1
  obtain ⟨rq,hrq⟩ := raw_of_morphism h hp.2.1
  obtain ⟨v,hv,hm⟩ := Instances.evaluation_instance h rr rs rp rq R
  have raw : N.Raw v (N.EvalRel r s p q R) := by
    refine ⟨hv,?_⟩
    intro z
    rw [hm z]
    simp only [raw_edge h hrr,raw_edge h hrs,raw_edge h hrp,raw_edge h hrq]
    constructor
    · rintro ⟨w,e,a,b,hr',hs',hrow,ez⟩
      exact ⟨w,b,⟨e,a,hr',hs',hrow⟩,ez⟩
    · rintro ⟨w,b,⟨e,a,hr',hs',hrow⟩,ez⟩
      exact ⟨w,e,a,b,hr',hs',hrow,ez⟩
  have func : N.Functional Q B (N.EvalRel r s p q R) := by
    refine ⟨?_,?_,?_⟩
    · rintro w b ⟨e,a,hr',hs',z,_,hq',_⟩
      exact ⟨(edge_typed h hq.1 hr').1,(edge_typed h hp.2.1 hq').2⟩
    · intro w hw
      obtain ⟨e,hr'⟩ := (edge_functional h hq.1).2.1 w hw
      obtain ⟨a,hs'⟩ := (edge_functional h hq.2.1).2.1 w hw
      obtain ⟨b,_,hb,_⟩ := he e (edge_typed h hq.1 hr').2 a (edge_typed h hq.2.1 hs').2
      exact ⟨b,e,a,hr',hs',hb⟩
    · rintro w b c ⟨e,a,hr',hs',hb⟩ ⟨e',a',hr'',hs'',hc⟩
      have ee := (edge_functional h hq.1).2.2 w e' e hr'' hr'
      have ea := (edge_functional h hq.2.1).2.2 w a' a hs'' hs'
      subst e'; subst a'
      obtain ⟨d,_,_,hd⟩ := he e (edge_typed h hq.1 hr').2 a (edge_typed h hq.2.1 hs').2
      obtain ⟨z,hpb,hb',hmb⟩ := hb
      obtain ⟨z',hpc,hc',hmc⟩ := hc
      have hbB := (edge_typed h hp.2.1 hb').2
      have hcB := (edge_typed h hp.2.1 hc').2
      exact (hd b ⟨hbB,z,hpb,hb',hmb⟩).trans (hd c ⟨hcB,z',hpc,hc',hmc⟩).symm
  exact morphism_of_raw h hq.1.1 hp.2.1.2.1 raw func

include h in
theorem curry_map {A B P p q X Q r s f E E0 R : U}
    (hp : N.Joint A B P p q) (hq : N.Joint X A Q r s) (hf : N.morphism Q B f)
    (hE : N.object E) (he : ∀ e, N.mem e E ↔ N.mem e E0 ∧ N.GoodRow A B p q R e)
    (pr : ∀ S, Subset N.toSignature S P → ∃ e, N.mem e E0 ∧ N.represents P R e S ∧
      ∀ e', N.mem e' E0 → N.represents P R e' S → e' = e) :
    ∃ k, N.morphism X E k ∧ ∀ x e, N.edge k x e ↔ N.CurryRel X E P p q r s f R x e := by
  obtain ⟨rp,hrp⟩ := raw_of_morphism h hp.1
  obtain ⟨rq,hrq⟩ := raw_of_morphism h hp.2.1
  obtain ⟨rr,hrr⟩ := raw_of_morphism h hq.1
  obtain ⟨rs,hrs⟩ := raw_of_morphism h hq.2.1
  obtain ⟨rf,hrf⟩ := raw_of_morphism h hf
  obtain ⟨v,hv,hm⟩ := Instances.curry_instance h X E P rp rq rr rs rf R
  have raw : N.Raw v (N.CurryRel X E P p q r s f R) := by
    refine ⟨hv,?_⟩
    intro z
    rw [hm z]
    simp only [raw_edge h hrp,raw_edge h hrq,raw_edge h hrr,raw_edge h hrs,raw_edge h hrf]
    constructor
    · rintro ⟨x,e,hx,he,hs,ez⟩
      exact ⟨x,e,⟨hx,he,fun w hw => ⟨(hs w hw).1,(hs w hw).2⟩⟩,ez⟩
    · rintro ⟨x,e,⟨hx,he,hs⟩,ez⟩
      exact ⟨x,e,hx,he,fun w hw => ⟨(hs w hw).1,(hs w hw).2⟩,ez⟩
  have repr : ∀ x S, (∀ z, N.mem z S ↔ N.mem z P ∧ N.Section p q r s f x z) →
      ∀ e, N.represents P R e S ↔ (∀ z, N.mem z P →
        (N.mem (N.pair e z) R ↔ N.Section p q r s f x z)) := by
    intro x S hs e
    constructor
    · intro hr z hz
      exact (hr z hz).symm.trans ⟨fun hm => ((hs z).1 hm).2,fun hm => (hs z).2 ⟨hz,hm⟩⟩
    · intro hr z hz
      exact ⟨fun hm => (hr z hz).2 ((hs z).1 hm).2,
        fun hm => (hs z).2 ⟨hz,(hr z hz).1 hm⟩⟩
  have func : N.Functional X E (N.CurryRel X E P p q r s f R) := by
    refine ⟨fun x e hr => ⟨hr.1,hr.2.1⟩,?_,?_⟩
    · intro x hx
      obtain ⟨S,hS,hs⟩ := section_exists h hp hq hf x
      obtain ⟨e,he0,hr,_⟩ := pr S ⟨hS,fun z hz => ((hs z).1 hz).1⟩
      have he' := (repr x S hs e).1 hr
      have good := section_good h hp hq hf hx he'
      exact ⟨e,hx,(he e).2 ⟨he0,good⟩,he'⟩
    · intro x e e' h1 h2
      obtain ⟨S,hS,hs⟩ := section_exists h hp hq hf x
      obtain ⟨d,_,_,hu⟩ := pr S ⟨hS,fun z hz => ((hs z).1 hz).1⟩
      exact (hu e ((he e).1 h1.2.1).1 ((repr x S hs e).2 h1.2.2)).trans
        (hu e' ((he e').1 h2.2.1).1 ((repr x S hs e').2 h2.2.2)).symm
  exact morphism_of_raw h hq.1.2.1 hE raw func

include h in
/-- Evaluation at a point is exactly the represented row, regardless of
    how the product of E and A is coded. -/
theorem eval_at {E A V l t ev p q R v e a : U}
    (hl : N.morphism V E l) (ht : N.morphism V A t)
    (eev : ∀ v b, N.edge ev v b ↔ N.EvalRel l t p q R v b)
    (he : N.edge l v e) (ha : N.edge t v a) :
    ∀ b, N.edge ev v b ↔ N.Row p q R e a b := by
  intro b
  constructor
  · intro hv
    obtain ⟨e',a',he',ha',hr⟩ := (eev v b).1 hv
    have eqe := (edge_functional h hl).2.2 v e' e he' he
    have eqa := (edge_functional h ht).2.2 v a' a ha' ha
    exact eqa ▸ (eqe ▸ hr)
  · intro hr
    exact (eev v b).2 ⟨e,a,he,ha,hr⟩

include h in
/-- The mediator of a product has the required components at each point. -/
theorem factor_components {Q V r s l t k f : U}
    (hk : N.morphism Q V k) (hleft : N.commutes l k f r) (hright : N.compEquals t k s)
    {w v x e a : U} (hwv : N.edge k w v) (hwx : N.edge r w x) (hxe : N.edge f x e)
    (hwa : N.edge s w a) : N.edge l v e ∧ N.edge t v a := by
  obtain ⟨v',hv',he'⟩ := (hleft w e).2 ⟨x,hwx,hxe⟩
  obtain ⟨v'',hv'',ha'⟩ := (hright w a).1 hwa
  have e' := (edge_functional h hk).2.2 w v' v hv' hwv
  have e'' := (edge_functional h hk).2.2 w v'' v hv'' hwv
  exact ⟨e' ▸ he',e'' ▸ ha'⟩

include h in
/-- If evaluation factors through a candidate transpose, all its rows are
    forced by that factorization. -/
theorem forced_rows {X A B E Q V P r s l t k f g ev p q R x e : U}
    (hp : N.Joint A B P p q) (hq : N.Joint X A Q r s)
    (hv : N.Joint E A V l t) (hk : N.morphism Q V k)
    (hf : N.morphism Q B f) (hg : N.morphism X E g)
    (eev : ∀ v b, N.edge ev v b ↔ N.EvalRel l t p q R v b)
    (hc : N.commutes l k g r) (hs : N.compEquals t k s) (hf' : N.compEquals ev k f)
    (hxe : N.edge g x e) :
    ∀ a b, N.Row p q R e a b ↔ ∃ w, N.edge r w x ∧ N.edge s w a ∧ N.edge f w b := by
  intro a b
  constructor
  · intro hab
    obtain ⟨z,hza,hzb,hm⟩ := hab
    obtain ⟨w,hw,_⟩ := hq.2.2 x a (edge_typed h hg hxe).1 (edge_typed h hp.1 hza).2
    obtain ⟨v,hv'⟩ := (edge_functional h hk).2.1 w hw.1
    have hcomp := factor_components h hk hc hs hv' hw.2.1 hxe hw.2.2
    have hev := (eval_at h hv.1 hv.2.1 eev hcomp.1 hcomp.2 b).2 ⟨z,hza,hzb,hm⟩
    exact ⟨w,hw.2.1,hw.2.2,(hf' w b).2 ⟨v,hv',hev⟩⟩
  · rintro ⟨w,hwx,hwa,hwb⟩
    obtain ⟨v,hkv,hev⟩ := (hf' w b).1 hwb
    have hcomp := factor_components h hk hc hs hkv hwx hxe hwa
    exact (eval_at h hv.1 hv.2.1 eev hcomp.1 hcomp.2 b).1 hev

include h in
theorem incidence_from_rows {A B P p q r s f R x e : U}
    (hp : N.Joint A B P p q)
    (rows : ∀ a b, N.Row p q R e a b ↔ ∃ w, N.edge r w x ∧ N.edge s w a ∧ N.edge f w b) :
    ∀ z, N.mem z P → (N.mem (N.pair e z) R ↔ N.Section p q r s f x z) := by
  intro z hz
  constructor
  · intro hm
    obtain ⟨a,ha⟩ := (edge_functional h hp.1).2.1 z hz
    obtain ⟨b,hb⟩ := (edge_functional h hp.2.1).2.1 z hz
    obtain ⟨w,hwx,hwa,hwb⟩ := (rows a b).1 ⟨z,ha,hb,hm⟩
    exact ⟨a,b,w,ha,hb,hwx,hwa,hwb⟩
  · rintro ⟨a,b,w,ha,hb,hwx,hwa,hwb⟩
    obtain ⟨z',ha',hb',hm⟩ := (rows a b).2 ⟨w,hwx,hwa,hwb⟩
    obtain ⟨d,_,hu⟩ := hp.2.2 a b (edge_typed h hp.1 ha).2 (edge_typed h hp.2.1 hb).2
    have ez := (hu z' ⟨(edge_typed h hp.1 ha').1,ha',hb'⟩).trans (hu z ⟨hz,ha,hb⟩).symm
    exact ez ▸ hm

include h in
theorem exponential_cones : ∀ A B, N.object A → N.object B → ∃ E V l t ev, N.exponential A B E V l t ev := by
  intro A B hA hB
  obtain ⟨P,p,q,_,hp⟩ := products_and_joint h A B hA hB
  obtain ⟨E0,R,hE0,_,_,pr⟩ := h.pr P hp.1.1
  obtain ⟨E,hE,he⟩ := good_rows h hp E0 R
  have hEobj := subobject_closed h hE0 hE (fun e hem => ((he e).1 hem).1)
  obtain ⟨V,l,t,_,hv⟩ := products_and_joint h E A hEobj hA
  have hvc := joint_product h hv
  obtain ⟨ev,hev,eev⟩ := evaluation_map h hp hv (fun e hem => ((he e).1 hem).2)
  refine ⟨E,V,l,t,ev,hvc,hev,?_⟩
  intro X Q r s f hqc hf
  have hq := cone_joint h hqc
  obtain ⟨g,hg,eg⟩ := curry_map h hp hq hf hEobj he pr
  obtain ⟨c,hc,_⟩ := composition_exists h hq.1 hg
  obtain ⟨k,hk,_⟩ := hvc.2.2 Q c s hc.1 hq.2.1
  have hleft : N.commutes l k g r := by
    intro w e
    exact (hk.2.1 w e).symm.trans (hc.2 w e)
  have forwards : ∀ w b, N.edge f w b → N.compositeEdge ev k w b := by
    intro w b hwb
    have hw := (edge_typed h hf hwb).1
    obtain ⟨x,hwx⟩ := (edge_functional h hq.1).2.1 w hw
    obtain ⟨a,hwa⟩ := (edge_functional h hq.2.1).2.1 w hw
    obtain ⟨e,hxe⟩ := (edge_functional h hg).2.1 x (edge_typed h hq.1 hwx).2
    obtain ⟨v,hkv⟩ := (edge_functional h hk.1).2.1 w hw
    have hcomp := factor_components h hk.1 hleft hk.2.2 hkv hwx hxe hwa
    have hrow := (section_row h hp hq hf ((eg x e).1 hxe).2.2 a b).2 ⟨w,hwx,hwa,hwb⟩
    exact ⟨v,hkv,(eval_at h hv.1 hv.2.1 eev hcomp.1 hcomp.2 b).2 hrow⟩
  have hfac : N.compEquals ev k f := by
    intro w b
    constructor
    · exact forwards w b
    · rintro ⟨v,hkv,heb⟩
      obtain ⟨b',hb'⟩ := (edge_functional h hf).2.1 w (edge_typed h hk.1 hkv).1
      obtain ⟨v',hkv',heb'⟩ := forwards w b' hb'
      have e := (edge_functional h hk.1).2.2 w v' v hkv' hkv
      have eb := (edge_functional h hev).2.2 v b' b (e ▸ heb') heb
      exact eb ▸ hb'
  refine ⟨g,⟨hg,k,hk.1,hleft,hk.2.2,hfac⟩,?_⟩
  rintro g' ⟨hg',k',hk',hc',hs',hf'⟩
  apply morphism_pointwise h hg' hg
  intro x e' e hxe' hxe
  have rows := forced_rows h hp hq hv hk' hf hg' eev hc' hs' hf' hxe'
  have hinc := incidence_from_rows h hp rows
  have hxe'' := (eg x e').2 ⟨(edge_typed h hg' hxe').1,(edge_typed h hg' hxe').2,hinc⟩
  exact (edge_functional h hg).2.2 x e' e hxe'' hxe

end Expansion
end NFUTopos

end

section

/- NFUTopos/ToposTheorem.lean -/
namespace NFUTopos
universe u
namespace Expansion
variable {U : Type u} {N : Expansion U} (h : N.Axioms)

include h in
theorem no_dominating_object : N.NoDominatingObject := by
  classical
  intro A hA
  obtain ⟨E,R,hE,_,_,pr⟩ := h.pr A hA
  refine ⟨E,hE,?_⟩
  rintro ⟨m,hm⟩
  have hi := injective_of_monic h hm
  obtain ⟨rm,hrm⟩ := raw_of_morphism h hm.1
  obtain ⟨S,hS,hs⟩ := Instances.mono_diag_instance h A R rm
  have hs' : ∀ a, N.mem a S ↔ N.mem a A ∧ ∃ e, N.edge m e a ∧ ¬ N.mem (N.pair e a) R := by
    intro a
    simpa only [raw_edge h hrm] using hs a
  obtain ⟨e,he,hrep,_⟩ := pr S ⟨hS,fun a ha => ((hs' a).1 ha).1⟩
  obtain ⟨a,hea⟩ := (edge_functional h hm.1).2.1 e he
  have ha := (edge_typed h hm.1 hea).2
  by_cases hr : N.mem (N.pair e a) R
  · have hmem := (hrep a ha).2 hr
    obtain ⟨_,e',hm',hn⟩ := (hs' a).1 hmem
    have ee := hi e' e a hm' hea
    exact hn (ee.symm ▸ hr)
  · have hmem := (hs' a).2 ⟨ha,e,hea,hr⟩
    exact hr ((hrep a ha).1 hmem)

include h in
theorem no_domain_set : N.NoDomainSet := by
  rintro ⟨D,hD,hd⟩
  have hobj : N.object D := ⟨hD,fun a ha => (hd a).1 ha⟩
  obtain ⟨B,hB,hn⟩ := no_dominating_object h D hobj
  obtain ⟨g,hg,eg⟩ := inclusion h B D hB hobj (fun a ha => (hd a).2 (hB.2 a ha))
  have hi : N.InjectiveEdges g := by
    intro x y a hx hy
    exact ((eg x a).1 hx).2.trans ((eg y a).1 hy).2.symm
  exact hn ⟨g,monic_of_injective h hg hi⟩

include h in
theorem no_empty_domain_set : N.NoEmptyDomainSet := by
  classical
  rintro ⟨E,hE,he⟩
  obtain ⟨S,_,hs⟩ := all_sets_is_object h
  obtain ⟨D,hD,hd⟩ := Instances.union_instance h E S
  apply no_domain_set h
  refine ⟨D,hD,?_⟩
  intro x
  rw [hd x,he x,hs x]
  constructor
  · rintro (⟨_,hx⟩ | hx)
    · exact hx
    · exact h.f3 x hx
  · intro hx
    by_cases hh : N.isSet x
    · exact Or.inr hh
    · exact Or.inl ⟨fun a ha => hh (h.base.sethood a x ha),hx⟩

include h in
theorem elementary_topos : N.ElementaryTopos := by
  obtain ⟨O,hO,_⟩ := empty_object h
  obtain ⟨T,hT,ht⟩ := singleton_object h O (h.f3 O hO.1)
  exact ⟨category_operations h,⟨T,terminal_of_singleton h hT ht⟩,
    product_cones h,equalizer_cones h,exponential_cones h,classifier_exists h⟩

end Expansion

/-- Exact frozen categorical endpoint, using only the revised axioms. -/
theorem topos_from_axioms_proof : ToposFromAxiomsGoal := by
  intro U N h
  exact ⟨Expansion.elementary_topos h,Expansion.nondegenerate h,
    Expansion.sets_are_objects h,Expansion.all_sets_is_object h,
    Expansion.no_dominating_object h⟩

end NFUTopos

end

section

/- NFUTopos/ModelEndpoint.lean -/
namespace NFUTopos
universe v w

/-- The exact target follows from the single-model transfer interface.
    This theorem is *conditional*: the existence of this input from an
    arbitrary ZFC model remains to be established in Lean. -/
theorem target_from_presentation {U : Type} {I : Type v} {W : Type w}
    {N : Signature U} {C : RankCut U I} (P : Presentation N C)
    (S : ShiftData N C.internal W) (hn : Nonempty U)
    (hs : ∀ x a, N.mem x a → N.isSet a)
    (he : ∀ a b, N.isSet a → N.isSet b → (∀ x, N.mem x a ↔ N.mem x b) → a = b) :
    HasTargetModel := by
  have ha := P.full_axioms_from_shift S hn hs he
  exact ⟨U,P.expansion,ha,Expansion.products_from_axioms ha,
    Expansion.elementary_topos ha,Expansion.nondegenerate ha,
    Expansion.sets_are_objects ha,Expansion.all_sets_is_object ha,
    Expansion.no_domain_set ha,Expansion.no_empty_domain_set ha,
    Expansion.no_dominating_object ha⟩

end NFUTopos

end

section

/- NFUTopos/Overspill.lean -/
namespace NFUTopos
universe u v

/-- Arithmetic data for the internal natural numbers of the intended source
    model. `least_bound` is an instance of internal least-number induction,
    not overspill. It must be derived from the source model's omega and
    separation; this interface does not assert existence from ZFC. -/
structure OmegaCutData (U : Type u) (I : Type v) where
  internal : (U → Prop) → Prop
  std : Nat → I
  le : I → I → Prop
  lt : I → I → Prop
  stage : I → U → Prop
  mono : ∀ i j, le i j → ∀ x, stage i x → stage j x
  large : I
  large_ge : ∀ n, le (std n) large
  nonstandard_ge : ∀ k, (∀ n, k ≠ std n) → ∀ n, le (std n) k
  pred : ∀ k, k ≠ std 0 → ∃ l, lt l k ∧ ∀ n, l = std n → k = std (n+1)
  least_bound : ∀ X, internal X →
    (∃ k, ∀ x, X x → stage k x) →
    ∃ k, (∀ x, X x → stage k x) ∧ ∀ l, lt l k → ¬ (∀ x, X x → stage l x)

namespace OmegaCutData
variable {U : Type u} {I : Type v} (O : OmegaCutData U I)

theorem overspill (X : U → Prop) (hX : O.internal X)
    (hstd : ∀ n, ∃ x, X x ∧ ¬ O.stage (O.std n) x) :
    ∃ k, (∀ n, O.le (O.std n) k) ∧ ∃ x, X x ∧ ¬ O.stage k x := by
  classical
  by_cases hb : ∃ x, X x ∧ ¬ O.stage O.large x
  · exact ⟨O.large,O.large_ge,hb⟩
  have hlarge : ∀ x, X x → O.stage O.large x := by
    intro x hx
    apply Classical.byContradiction
    intro hn
    exact hb ⟨x,hx,hn⟩
  obtain ⟨k,hk,hmin⟩ := O.least_bound X hX ⟨O.large,hlarge⟩
  have hns : ∀ n, k ≠ O.std n := by
    intro n e
    obtain ⟨x,hx,hn⟩ := hstd n
    exact hn (e ▸ hk x hx)
  obtain ⟨l,hl,hpred⟩ := O.pred k (hns 0)
  have hlns : ∀ n, l ≠ O.std n := by
    intro n e
    exact hns (n+1) (hpred n e)
  have hbad : ∃ x, X x ∧ ¬ O.stage l x := by
    apply Classical.byContradiction
    intro hn
    apply hmin l hl
    intro x hx
    apply Classical.byContradiction
    intro hs
    exact hn ⟨x,hx,hs⟩
  exact ⟨l,O.nonstandard_ge l hlns,hbad⟩

def rankCut : RankCut U I :=
  ⟨O.internal,O.std,O.le,O.stage,O.mono,O.overspill⟩

end OmegaCutData
end NFUTopos

end

section

/- NFUTopos/CategoryLaws.lean -/
namespace NFUTopos
universe u
namespace Expansion
variable {U : Type u} {N : Expansion U} (h : N.Axioms)

include h in
/-- Identity and associativity are equalities of the actual NFU graph sets. -/
theorem left_identity {A B f i k : U} (hf : N.morphism A B f)
    (hi : N.identityGraph B i) (hk : N.morphism A B k) (hc : N.compEquals i f k) : k = f := by
  apply morphism_ext h hk hf
  intro a b
  rw [hc a b]
  constructor
  · rintro ⟨c,hfc,hic⟩
    exact ((hi.2 c b).1 hic).2 ▸ hfc
  · intro hfb
    exact ⟨b,hfb,(hi.2 b b).2 ⟨(edge_typed h hf hfb).2,rfl⟩⟩

include h in
theorem right_identity {A B f i k : U} (hf : N.morphism A B f)
    (hi : N.identityGraph A i) (hk : N.morphism A B k) (hc : N.compEquals f i k) : k = f := by
  apply morphism_ext h hk hf
  intro a b
  rw [hc a b]
  constructor
  · rintro ⟨c,hic,hfc⟩
    exact ((hi.2 a c).1 hic).2.symm ▸ hfc
  · intro hfb
    exact ⟨a,(hi.2 a a).2 ⟨(edge_typed h hf hfb).1,rfl⟩,hfb⟩

include h in
theorem associative {A D f g k gf kg x y : U}
    (hx : N.morphism A D x) (hy : N.morphism A D y)
    (hgf : N.compEquals g f gf) (hkg : N.compEquals k g kg)
    (hleft : N.compEquals k gf x) (hright : N.compEquals kg f y) : x = y := by
  apply morphism_ext h hx hy
  intro a d
  rw [hleft a d,hright a d]
  constructor
  · rintro ⟨c,hac,hcd⟩
    obtain ⟨b,hab,hbc⟩ := (hgf a c).1 hac
    exact ⟨b,hab,(hkg b d).2 ⟨c,hbc,hcd⟩⟩
  · rintro ⟨b,hab,hbd⟩
    obtain ⟨c,hbc,hcd⟩ := (hkg b d).1 hbd
    exact ⟨c,(hgf a c).2 ⟨b,hab,hbc⟩,hcd⟩

theorem arrow_from_terminal_monic {T A f : U} (hT : N.terminal T)
    (hf : N.morphism T A f) : N.monic T A f := by
  refine ⟨hf,?_⟩
  intro X g k hg hk _
  obtain ⟨u,_,hu⟩ := hT.2 X hg.1
  exact (hu g hg).trans (hu k hk).symm
end Expansion
end NFUTopos

end

section

/- NFUTopos/ZFLogic.lean -/
namespace NFUTopos
universe u

namespace ZFFormula

def neg (p : ZFFormula) : ZFFormula := .imp p .bot
def conj (p q : ZFFormula) : ZFFormula := (p.imp q.neg).neg
def disj (p q : ZFFormula) : ZFFormula := p.neg.imp q
def iff (p q : ZFFormula) : ZFFormula := (p.imp q).conj (q.imp p)
def ex (i : Nat) (p : ZFFormula) : ZFFormula := (.all i p.neg : ZFFormula).neg

@[simp] theorem eval_neg {U : Type u} (m : U → U → Prop) (v : Nat → U) (p : ZFFormula) :
    p.neg.eval m v ↔ ¬ p.eval m v := Iff.rfl
@[simp] theorem eval_conj {U : Type u} (m : U → U → Prop) (v : Nat → U) (p q : ZFFormula) :
    (p.conj q).eval m v ↔ p.eval m v ∧ q.eval m v := by
  classical
  change (¬ (p.eval m v → ¬ q.eval m v)) ↔ _
  constructor
  · intro h
    constructor
    · apply Classical.byContradiction
      intro hn
      exact h (fun hp => False.elim (hn hp))
    · apply Classical.byContradiction
      intro hn
      exact h (fun _ => hn)
  · intro h hn
    exact hn h.1 h.2
@[simp] theorem eval_disj {U : Type u} (m : U → U → Prop) (v : Nat → U) (p q : ZFFormula) :
    (p.disj q).eval m v ↔ p.eval m v ∨ q.eval m v := by
  classical
  change ((¬ p.eval m v) → q.eval m v) ↔ _
  constructor
  · intro h
    by_cases hp : p.eval m v
    · exact Or.inl hp
    · exact Or.inr (h hp)
  · intro h hp
    exact h.elim (fun h' => False.elim (hp h')) id
@[simp] theorem eval_iff {U : Type u} (m : U → U → Prop) (v : Nat → U) (p q : ZFFormula) :
    (p.iff q).eval m v ↔ (p.eval m v ↔ q.eval m v) := by
  rw [iff, eval_conj]
  change ((p.eval m v → q.eval m v) ∧ (q.eval m v → p.eval m v)) ↔ _
  exact ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.mp,h.mpr⟩⟩
@[simp] theorem eval_ex {U : Type u} (m : U → U → Prop) (v : Nat → U) (i : Nat) (p : ZFFormula) :
    (ex i p).eval m v ↔ ∃ x, p.eval m (update v i x) := by
  classical
  change (¬ ∀ x, ¬ p.eval m (update v i x)) ↔ _
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    exact h (fun x hx => hn ⟨x,hx⟩)
  · rintro ⟨x,hx⟩ h
    exact h x hx

/-- A finite bound on every variable name, bound or free. -/
def bound : ZFFormula → Nat
  | .eq i j | .mem i j => max i j + 1
  | .bot => 0
  | .imp p q => max p.bound q.bound
  | .all i p => max (i+1) p.bound

theorem eval_agree {U : Type u} (m : U → U → Prop) (p : ZFFormula)
    (v w : Nat → U) (h : ∀ i, i < p.bound → v i = w i) :
    p.eval m v ↔ p.eval m w := by
  induction p generalizing v w with
  | eq i j =>
    change v i = v j ↔ w i = w j
    rw [h i (by simp only [bound]; omega), h j (by simp only [bound]; omega)]
  | mem i j =>
    change m (v i) (v j) ↔ m (w i) (w j)
    rw [h i (by simp only [bound]; omega), h j (by simp only [bound]; omega)]
  | bot => exact Iff.rfl
  | imp p q ip iq =>
    have hp := ip v w (fun i hi => h i (by simp only [bound]; omega))
    have hq := iq v w (fun i hi => h i (by simp only [bound]; omega))
    change (p.eval m v → q.eval m v) ↔ (p.eval m w → q.eval m w)
    exact ⟨fun f x => hq.mp (f (hp.mpr x)), fun f x => hq.mpr (f (hp.mp x))⟩
  | all i p ih =>
    change (∀ x, p.eval m (update v i x)) ↔ (∀ x, p.eval m (update w i x))
    have hh : ∀ x, p.eval m (update v i x) ↔ p.eval m (update w i x) := by
      intro x
      apply ih
      intro j hj
      by_cases e : j = i
      · simp [update,e]
      · simp only [update,e,if_false]
        exact h j (by simp only [bound]; omega)
    exact ⟨fun f x => (hh x).mp (f x), fun f x => (hh x).mpr (f x)⟩

/-- Uniform injective renaming, including bound variables. -/
def rename (f : Nat → Nat) : ZFFormula → ZFFormula
  | .eq i j => .eq (f i) (f j)
  | .mem i j => .mem (f i) (f j)
  | .bot => .bot
  | .imp p q => .imp (rename f p) (rename f q)
  | .all i p => .all (f i) (rename f p)

theorem eval_rename {U : Type u} (m : U → U → Prop) (f : Nat → Nat)
    (hf : ∀ i j, f i = f j → i = j) (p : ZFFormula) (v : Nat → U) :
    (p.rename f).eval m v ↔ p.eval m (fun i => v (f i)) := by
  induction p generalizing v with
  | eq i j => exact Iff.rfl
  | mem i j => exact Iff.rfl
  | bot => exact Iff.rfl
  | imp p q ip iq =>
    change ((p.rename f).eval m v → (q.rename f).eval m v) ↔ _
    exact ⟨fun h x => (iq v).mp (h ((ip v).mpr x)),
      fun h x => (iq v).mpr (h ((ip v).mp x))⟩
  | all i p ih =>
    have hu : ∀ x : U, (fun j => update v (f i) x (f j)) =
        update (fun j => v (f j)) i x := by
      intro x
      funext j
      by_cases e : j = i
      · subst j; simp [update]
      · have hn : f j ≠ f i := fun h => e (hf _ _ h)
        simp [update,e,hn]
    change (∀ x, (p.rename f).eval m (update v (f i) x)) ↔ _
    constructor
    · intro h x
      have hh := (ih (update v (f i) x)).mp (h x)
      rw [hu x] at hh
      exact hh
    · intro h x
      apply (ih (update v (f i) x)).mpr
      rw [hu x]
      exact h x

end ZFFormula
end NFUTopos

end

section

/- NFUTopos/SkolemHull.lean -/
namespace NFUTopos
universe u

/-- A Skolem symbol has a finite arity, a pure membership formula, and the
    index of its witness variable. Fixed constants include the nonstandard
    natural-number marker and a default element. Integer constants are the
    order indiscernibles. -/
inductive EMTerm where
  | fixed : Nat → EMTerm
  | ind : Int → EMTerm
  | app : (p : ZFFormula) → (i n : Nat) → (Fin n → EMTerm) → EMTerm

namespace EMTerm

def eval {W : Type u} (c : Nat → W) (d : Int → W)
    (op : (p : ZFFormula) → (i n : Nat) → (Fin n → W) → W) : EMTerm → W
  | .fixed i => c i
  | .ind i => d i
  | .app p i n args => op p i n (fun k => eval c d op (args k))

def shift (k : Int) : EMTerm → EMTerm
  | .fixed i => .fixed i
  | .ind i => .ind (i+k)
  | .app p i n args => .app p i n (fun a => shift k (args a))

theorem shift_zero (s : EMTerm) : s.shift 0 = s := by
  induction s with
  | fixed i => rfl
  | ind i => simp [shift]
  | app p i n args ih =>
    have hh : (fun a => (args a).shift 0) = args := funext ih
    simp only [shift, hh]

theorem shift_add (s : EMTerm) (k l : Int) : (s.shift k).shift l = s.shift (k+l) := by
  induction s with
  | fixed i => rfl
  | ind i => simp [shift, Int.add_assoc]
  | app p i n args ih =>
    have hh : (fun a => ((args a).shift k).shift l) = (fun a => (args a).shift (k+l)) := funext ih
    simp only [shift, hh]
end EMTerm

/-- Valuation obtained from a finite tuple, with a default outside its length. -/
def tupleVal {W : Type u} (z : W) {n : Nat} (a : Fin n → W) (i : Nat) : W :=
  if h : i < n then a ⟨i,h⟩ else z

/-- Skolem functions exist in any nonempty model by metatheoretic choice.
    They do not require definable global choice in the source model. -/
noncomputable def chooseSkolem {W : Type u} (m : W → W → Prop) (z : W)
    (p : ZFFormula) (i n : Nat) (a : Fin n → W) : W := by
  classical
  exact if h : ∃ w, p.eval m (update (tupleVal z a) i w)
    then Classical.choose h else z

theorem chooseSkolem_spec {W : Type u} (m : W → W → Prop) (z : W)
    (p : ZFFormula) (i n : Nat) (a : Fin n → W)
    (h : ∃ w, p.eval m (update (tupleVal z a) i w)) :
    p.eval m (update (tupleVal z a) i (chooseSkolem m z p i n a)) := by
  classical
  simpa only [chooseSkolem, dif_pos h] using Classical.choose_spec h

/-- Concrete term hull of the given Skolemized structure. -/
structure EMData (W : Type u) where
  mem : W → W → Prop
  fixed : Nat → W
  inds : Int → W
  op : (p : ZFFormula) → (i n : Nat) → (Fin n → W) → W
  witness : ∀ (p : ZFFormula) (i n : Nat) (a : Fin n → W), (∃ w, p.eval mem (update (tupleVal (fixed 0) a) i w)) →
    p.eval mem (update (tupleVal (fixed 0) a) i (op p i n a))

namespace EMData
variable {W : Type u} (M : EMData W)

def value (s : EMTerm) : W := s.eval M.fixed M.inds M.op
def Hull : Type u := {x : W // ∃ s : EMTerm, M.value s = x}
def termIn (s : EMTerm) : M.Hull := ⟨M.value s, s,rfl⟩
def hmem (x y : M.Hull) : Prop := M.mem x.val y.val

noncomputable def repr (x : M.Hull) : EMTerm := Classical.choose x.property
theorem repr_value (x : M.Hull) : M.value (M.repr x) = x.val := Classical.choose_spec x.property

theorem mk_repr (x : M.Hull) : M.termIn (M.repr x) = x := Subtype.ext (M.repr_value x)

def fixedIn (i : Nat) : M.Hull := M.termIn (.fixed i)
def indIn (i : Int) : M.Hull := M.termIn (.ind i)
instance : Nonempty M.Hull := ⟨M.fixedIn 0⟩

/-- Every pure first-order existential statement with hull parameters has
    a witness in the hull if it has one in the ambient model. -/
theorem witness_in_hull (p : ZFFormula) (i : Nat) (v : Nat → M.Hull)
    (h : ∃ w : W, p.eval M.mem (update (fun k => (v k).val) i w)) :
    ∃ w : M.Hull, p.eval M.mem (update (fun k => (v k).val) i w.val) := by
  classical
  let n := p.bound
  let ts : Fin n → EMTerm := fun k => M.repr (v k.val)
  let a : Fin n → W := fun k => M.value (ts k)
  have agree (w : W) : p.eval M.mem (update (tupleVal (M.fixed 0) a) i w) ↔
      p.eval M.mem (update (fun k => (v k).val) i w) := by
    apply p.eval_agree
    intro k hk
    by_cases e : k = i
    · simp [update,e]
    · simp only [update,e,if_false]
      have hk' : k < n := hk
      simp only [tupleVal,dif_pos hk',a,ts]
      exact M.repr_value (v k)
  obtain ⟨w,hw⟩ := h
  have hs := M.witness p i n a ⟨w,(agree w).mpr hw⟩
  let q := M.termIn (.app p i n ts)
  exact ⟨q,(agree q.val).mp hs⟩

theorem val_update (v : Nat → M.Hull) (i : Nat) (x : M.Hull) :
    (fun k => (update v i x k).val) = update (fun k => (v k).val) i x.val := by
  funext k
  by_cases h : k = i <;> simp [update,h]

/-- Tarski--Vaught proof by formula induction for the entire pure syntax. -/
theorem elementary (p : ZFFormula) (v : Nat → M.Hull) :
    p.eval M.hmem v ↔ p.eval M.mem (fun k => (v k).val) := by
  classical
  induction p generalizing v with
  | eq i j =>
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  | mem i j => exact Iff.rfl
  | bot => exact Iff.rfl
  | imp p q ip iq =>
    change (p.eval M.hmem v → q.eval M.hmem v) ↔ _
    exact ⟨fun h x => (iq v).mp (h ((ip v).mpr x)),
      fun h x => (iq v).mpr (h ((ip v).mp x))⟩
  | all i p ih =>
    change (∀ x : M.Hull, p.eval M.hmem (update v i x)) ↔
      ∀ x : W, p.eval M.mem (update (fun k => (v k).val) i x)
    constructor
    · intro h x
      apply Classical.byContradiction
      intro hn
      have hex : ∃ w : W, p.neg.eval M.mem (update (fun k => (v k).val) i w) := ⟨x,hn⟩
      obtain ⟨w,hw⟩ := M.witness_in_hull p.neg i v hex
      have hgood := (ih (update v i w)).mp (h w)
      rw [M.val_update] at hgood
      exact hw hgood
    · intro h x
      apply (ih (update v i x)).mpr
      rw [M.val_update]
      exact h x.val

/-- This is the atomic term consequence of order indiscernibility. It is
    explicitly an input, not an assumption on the final consistency theorem.
    The compactness/Ramsey construction must produce this property. -/
def ShiftInvariant : Prop :=
  ∀ k : Int, ∀ s t : EMTerm,
    (M.value s = M.value t ↔ M.value (s.shift k) = M.value (t.shift k)) ∧
    (M.mem (M.value s) (M.value t) ↔ M.mem (M.value (s.shift k)) (M.value (t.shift k)))

noncomputable def shiftMap (k : Int) (x : M.Hull) : M.Hull := M.termIn ((M.repr x).shift k)

theorem shiftMap_term (h : M.ShiftInvariant) (k : Int) (s : EMTerm) :
    M.shiftMap k (M.termIn s) = M.termIn (s.shift k) := by
  apply Subtype.ext
  exact (h k (M.repr (M.termIn s)) s).1.mp (M.repr_value (M.termIn s))

theorem shiftMap_zero (h : M.ShiftInvariant) (x : M.Hull) : M.shiftMap 0 x = x := by
  apply Subtype.ext
  change M.value ((M.repr x).shift 0) = x.val
  rw [EMTerm.shift_zero, M.repr_value]

theorem shiftMap_comp (h : M.ShiftInvariant) (k l : Int) (x : M.Hull) :
    M.shiftMap l (M.shiftMap k x) = M.shiftMap (k+l) x := by
  calc
    M.shiftMap l (M.shiftMap k x) = M.shiftMap l (M.shiftMap k (M.termIn (M.repr x))) := by rw [M.mk_repr]
    _ = M.shiftMap l (M.termIn ((M.repr x).shift k)) := by rw [M.shiftMap_term h]
    _ = M.termIn (((M.repr x).shift k).shift l) := M.shiftMap_term h l _
    _ = M.termIn ((M.repr x).shift (k+l)) := by rw [EMTerm.shift_add]
    _ = M.shiftMap (k+l) (M.termIn (M.repr x)) := (M.shiftMap_term h _ _).symm
    _ = M.shiftMap (k+l) x := by rw [M.mk_repr]

theorem shiftMap_mem (h : M.ShiftInvariant) (k : Int) (x y : M.Hull) :
    M.hmem (M.shiftMap k x) (M.shiftMap k y) ↔ M.hmem x y := by
  change M.mem (M.value ((M.repr x).shift k)) (M.value ((M.repr y).shift k)) ↔ M.mem x.val y.val
  have hh := (h k (M.repr x) (M.repr y)).2.symm
  rw [M.repr_value x, M.repr_value y] at hh
  exact hh

theorem shiftMap_fixed (h : M.ShiftInvariant) (k : Int) (i : Nat) :
    M.shiftMap k (M.fixedIn i) = M.fixedIn i := M.shiftMap_term h k (.fixed i)

theorem shiftMap_ind (h : M.ShiftInvariant) (k i : Int) :
    M.shiftMap k (M.indIn i) = M.indIn (i+k) := M.shiftMap_term h k (.ind i)

/-- Explicit membership automorphism, with a two-sided inverse. -/
structure MemAutomorphism (U : Type u) (m : U → U → Prop) where
  toFun : U → U
  invFun : U → U
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x
  mem_iff : ∀ x y, m (toFun x) (toFun y) ↔ m x y

noncomputable def automorphism (h : M.ShiftInvariant) (k : Int) : MemAutomorphism M.Hull M.hmem where
  toFun := M.shiftMap k
  invFun := M.shiftMap (-k)
  left_inv := by
    intro x
    rw [M.shiftMap_comp h]
    have hk : k + -k = 0 := by omega
    rw [hk]
    exact M.shiftMap_zero h x
  right_inv := by
    intro x
    rw [M.shiftMap_comp h]
    have hk : -k + k = 0 := by omega
    rw [hk]
    exact M.shiftMap_zero h x
  mem_iff := M.shiftMap_mem h k

end EMData
end NFUTopos

end

section

/- NFUTopos/ZFCFormulaSpec.lean -/
namespace NFUTopos
universe u
namespace ZFCode
open ZFFormula

def high (i : Nat) : Nat := i+10

def params {U : Type u} (v : Nat → U) : Nat → U := fun k => v (high k)

def extend {U : Type u} (v : Nat → U) : Nat → U := fun k => v (k-10)

def inst1 (p : ZFFormula) (i x : Nat) : ZFFormula :=
  .all (high i) (.imp (.eq (high i) x) (p.rename high))

def inst2 (p : ZFFormula) (i j x y : Nat) : ZFFormula :=
  .all (high i) (.all (high j) (.imp (.eq (high i) x)
    (.imp (.eq (high j) y) (p.rename high))))

def extensionality : ZFFormula :=
  .all 0 (.all 1 (.imp (.all 2 ((.mem 2 0 : ZFFormula).iff (.mem 2 1))) (.eq 0 1)))

def empty : ZFFormula := ex 0 (.all 1 ((.mem 1 0 : ZFFormula).neg))

def pairing : ZFFormula :=
  .all 0 (.all 1 (ex 2 (.all 3 ((.mem 3 2 : ZFFormula).iff ((.eq 3 0 : ZFFormula).disj (.eq 3 1))))))

def union : ZFFormula :=
  .all 0 (ex 1 (.all 2 ((.mem 2 1 : ZFFormula).iff (ex 3 ((.mem 3 0 : ZFFormula).conj (.mem 2 3))))))

def power : ZFFormula :=
  .all 0 (ex 1 (.all 2 ((.mem 2 1 : ZFFormula).iff (.all 3 (.imp (.mem 3 2) (.mem 3 0))))))

def infinity : ZFFormula :=
  ex 0 ((ex 1 ((.mem 1 0 : ZFFormula).conj (.all 2 ((.mem 2 1 : ZFFormula).neg)))).conj
    (.all 1 (.imp (.mem 1 0) (ex 2 ((.mem 2 0 : ZFFormula).conj
      (.all 3 ((.mem 3 2 : ZFFormula).iff ((.mem 3 1 : ZFFormula).disj (.eq 3 1)))))))))

def foundation : ZFFormula :=
  .all 0 (.imp (ex 1 (.mem 1 0)) (ex 1 ((.mem 1 0 : ZFFormula).conj
    (.all 2 (.imp (.mem 2 1) ((.mem 2 0 : ZFFormula).neg))))))

def choice : ZFFormula :=
  .all 0 (.imp (.all 1 (.imp (.mem 1 0) (ex 2 (.mem 2 1))))
    (.imp (.all 1 (.all 2 (.imp (.mem 1 0) (.imp (.mem 2 0) (.imp ((.eq 1 2 : ZFFormula).neg)
      (.all 3 (.imp (.mem 3 1) ((.mem 3 2 : ZFFormula).neg))))))))
      (ex 4 (.all 1 (.imp (.mem 1 0) (ex 2 ((.mem 2 1 : ZFFormula).conj
        ((.mem 2 4 : ZFFormula).conj (.all 3 (.imp (.mem 3 1) (.imp (.mem 3 4) (.eq 3 2))))))))))))

def separation (p : ZFFormula) (i : Nat) : ZFFormula :=
  .all 0 (ex 1 (.all 2 ((.mem 2 1 : ZFFormula).iff
    ((.mem 2 0 : ZFFormula).conj (inst1 p i 2)))))

def replacement (p : ZFFormula) (i j : Nat) : ZFFormula :=
  .all 0 (.imp (.all 1 (.imp (.mem 1 0) (ex 2 ((inst2 p i j 1 2).conj
    (.all 3 (.imp (inst2 p i j 1 3) (.eq 3 2)))))))
    (ex 4 (.all 2 ((.mem 2 4 : ZFFormula).iff (ex 1 ((.mem 1 0 : ZFFormula).conj
      (inst2 p i j 1 2)))))))

inductive IsAxiom : ZFFormula → Prop where
  | ext : IsAxiom extensionality
  | empty : IsAxiom ZFCode.empty
  | pair : IsAxiom pairing
  | union : IsAxiom ZFCode.union
  | power : IsAxiom ZFCode.power
  | infinity : IsAxiom ZFCode.infinity
  | foundation : IsAxiom ZFCode.foundation
  | choice : IsAxiom ZFCode.choice
  | sep (p : ZFFormula) (i : Nat) : IsAxiom (separation p i)
  | repl (p : ZFFormula) (i j : Nat) (h : i ≠ j) : IsAxiom (replacement p i j)

def Models {U : Type u} (m : U → U → Prop) : Prop :=
  ∀ p, IsAxiom p → ∀ v, p.eval m v

end ZFCode
end NFUTopos

end

section

/- NFUTopos/ZFCEncoding.lean -/
namespace NFUTopos
universe u

namespace ZFCode
open ZFFormula

@[simp] theorem update_at {U : Type u} (v : Nat → U) (i : Nat) (x : U) :
    update v i x i = x := by simp [update]
@[simp] theorem update_off {U : Type u} (v : Nat → U) (i j : Nat) (x : U) (h : j ≠ i) :
    update v i x j = v j := by simp [update,h]

-- The low ten names are reserved for binders in axiom templates. Every
-- original formula name (including shadowing binders) is moved up by ten.
theorem high_inj : ∀ i j, high i = high j → i = j := by
  intro i j h; simp only [high] at h; omega
@[simp] theorem params_low_update {U : Type u} (v : Nat → U) (i : Nat) (x : U) (h : i < 10) :
    params (update v i x) = params v := by
  funext k
  have hn : high k ≠ i := by simp only [high]; omega
  exact update_off v i (high k) x hn
@[simp] theorem params_high_update {U : Type u} (v : Nat → U) (i : Nat) (x : U) :
    params (update v (high i) x) = update (params v) i x := by
  funext k
  by_cases e : k = i
  · subst k; simp [params]
  · have hh : high k ≠ high i := fun h => e (high_inj _ _ h)
    simp [params,update,e,hh]

/- Assign arbitrary parameters to high names. -/
@[simp] theorem params_extend {U : Type u} (v : Nat → U) : params (extend v) = v := by
  funext k
  simp [params,extend,high]

/- Syntactic substitution through equality, without capture. The original
    formula is injectively renamed first, including its own bound variables. -/
@[simp] theorem eval_inst1 {U : Type u} (m : U → U → Prop) (v : Nat → U)
    (p : ZFFormula) (i x : Nat) (hx : x < 10) :
    (inst1 p i x).eval m v ↔ p.eval m (update (params v) i (v x)) := by
  have hxi : x ≠ high i := by simp only [high]; omega
  have he (w : U) : (p.rename high).eval m (update v (high i) w) ↔
      p.eval m (update (params v) i w) := by
    have h := p.eval_rename m high high_inj (update v (high i) w)
    change _ ↔ p.eval m (params (update v (high i) w)) at h
    simpa only [params_high_update] using h
  change (∀ w, update v (high i) w (high i) = update v (high i) w x →
    (p.rename high).eval m (update v (high i) w)) ↔ _
  simp only [update_at,update_off v (high i) x _ hxi,he]
  exact ⟨fun h => h (v x) rfl, fun h w e => e.symm ▸ h⟩

@[simp] theorem eval_inst2 {U : Type u} (m : U → U → Prop) (v : Nat → U)
    (p : ZFFormula) (i j x y : Nat) (hij : i ≠ j) (hx : x < 10) (hy : y < 10) :
    (inst2 p i j x y).eval m v ↔
      p.eval m (update (update (params v) i (v x)) j (v y)) := by
  have hhij : high i ≠ high j := fun h => hij (high_inj _ _ h)
  have hxi : x ≠ high i := by simp only [high]; omega
  have hxj : x ≠ high j := by simp only [high]; omega
  have hyi : y ≠ high i := by simp only [high]; omega
  have hyj : y ≠ high j := by simp only [high]; omega
  have he (u w : U) : (p.rename high).eval m (update (update v (high i) u) (high j) w) ↔
      p.eval m (update (update (params v) i u) j w) := by
    have h := p.eval_rename m high high_inj (update (update v (high i) u) (high j) w)
    change _ ↔ p.eval m (params (update (update v (high i) u) (high j) w)) at h
    simpa only [params_high_update] using h
  change (∀ u w, update (update v (high i) u) (high j) w (high i) =
      update (update v (high i) u) (high j) w x →
      update (update v (high i) u) (high j) w (high j) =
      update (update v (high i) u) (high j) w y →
      (p.rename high).eval m (update (update v (high i) u) (high j) w)) ↔ _
  simp only [update_at,update_off _ _ _ _ hhij,update_off _ _ _ _ hxi,
    update_off _ _ _ _ hxj,update_off _ _ _ _ hyi,update_off _ _ _ _ hyj,he]
  constructor
  · intro h; exact h (v x) (v y) rfl rfl
  · intro h u w hu hw
    subst u; subst w; exact h

-- First-order formulas for the exact fields of the frozen ZFCAxioms.
/- Formulas are satisfied under every valuation. The only open formulas are
    schema instances, whose high free names stand for arbitrary parameters. -/
-- Small, explicit evaluator lemmas keep simplification from unfolding a
-- schema's arbitrary formula p, or the low/high valuation infrastructure.
@[simp] theorem eval_eq {U : Type u} (m : U → U → Prop) (v : Nat → U) (i j : Nat) :
    (ZFFormula.eq i j).eval m v ↔ v i = v j := Iff.rfl
@[simp] theorem eval_mem {U : Type u} (m : U → U → Prop) (v : Nat → U) (i j : Nat) :
    (ZFFormula.mem i j).eval m v ↔ m (v i) (v j) := Iff.rfl
@[simp] theorem eval_all {U : Type u} (m : U → U → Prop) (v : Nat → U) (i : Nat) (p : ZFFormula) :
    (ZFFormula.all i p).eval m v ↔ ∀ x, p.eval m (update v i x) := Iff.rfl
@[simp] theorem eval_imp {U : Type u} (m : U → U → Prop) (v : Nat → U) (p q : ZFFormula) :
    (ZFFormula.imp p q).eval m v ↔ (p.eval m v → q.eval m v) := Iff.rfl

/- Frozen semantic ZFC implies satisfaction of the explicitly encoded
    first-order axiom formulas, including *every* separation and replacement
    instance. -/
theorem models_of_axioms {U : Type u} {m : U → U → Prop} (h : ZFCAxioms m) : Models m := by
  intro p hp v
  cases hp with
  | ext => simpa [extensionality] using h.extensionality
  | empty => simpa [ZFCode.empty] using h.empty
  | pair => simpa [pairing] using h.pairing
  | union => simpa [ZFCode.union] using h.union
  | power => simpa [ZFCode.power] using h.power
  | infinity => simpa [ZFCode.infinity] using h.infinity
  | foundation => simpa [ZFCode.foundation] using h.foundation
  | choice => simpa [ZFCode.choice] using h.choice
  | sep p i => simpa [separation] using h.separation p (params v) i
  | repl p i j hij => simpa [replacement,hij] using (fun a => h.replacement p (params v) i j a hij)

/- Conversely, no source-theory axiom is lost in the formula encoding. -/
theorem axioms_of_models {U : Type u} {m : U → U → Prop} (hn : Nonempty U) (h : Models m) :
    ZFCAxioms m := by
  classical
  let v : Nat → U := fun _ => Classical.choice hn
  refine ⟨hn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [extensionality] using h _ .ext v
  · simpa [ZFCode.empty] using h _ .empty v
  · simpa [pairing] using h _ .pair v
  · simpa [ZFCode.union] using h _ .union v
  · simpa [ZFCode.power] using h _ .power v
  · simpa [ZFCode.infinity] using h _ .infinity v
  · simpa [ZFCode.foundation] using h _ .foundation v
  · intro p w i
    simpa [separation] using h _ (.sep p i) (extend w)
  · intro p w i j a hij
    have hh := h _ (.repl p i j hij) (extend w)
    simp [replacement,hij] at hh
    exact hh a
  · simpa [ZFCode.choice] using h _ .choice v

end ZFCode

namespace EMData
variable {W : Type u} (M : EMData W)

/- The Skolem hull is an actual ZFC model, not just an atomic substructure,
    if the ambient model satisfies the frozen ZFC specification. -/
theorem hull_zfc (h : ZFCAxioms M.mem) : ZFCAxioms M.hmem := by
  apply ZFCode.axioms_of_models (inferInstance : Nonempty M.Hull)
  intro p hp v
  exact (M.elementary p v).mpr (ZFCode.models_of_axioms h p hp (fun k => (v k).val))

end EMData
end NFUTopos

end

section

/- NFUTopos/Ramsey.lean -/
namespace NFUTopos
namespace Ramsey

/-- Unbounded subsets of the external standard natural numbers. -/
def Unbounded (S : Nat → Prop) : Prop := ∀ k, ∃ x, k < x ∧ S x

def Increasing : List Nat → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x < y) ∧ Increasing xs

def Homogeneous (S : Nat → Prop) (n : Nat) (color : List Nat → Bool) : Prop :=
  ∃ b : Bool, ∀ xs : List Nat, xs.length = n → Increasing xs →
    (∀ x ∈ xs, S x) → color xs = b

theorem restrict_homogeneous {S T : Nat → Prop} {n : Nat} {color : List Nat → Bool}
    (h : Homogeneous S n color) (hsub : ∀ x, T x → S x) : Homogeneous T n color := by
  obtain ⟨b,hb⟩ := h
  exact ⟨b,fun xs hn hi hm => hb xs hn hi (fun x hx => hsub x (hm x hx))⟩

theorem tail_unbounded {S : Nat → Prop} (h : Unbounded S) (a : Nat) :
    Unbounded (fun x => S x ∧ a < x) := by
  intro k
  obtain ⟨x,hx,hS⟩ := h (max k a)
  exact ⟨x,by omega,hS,by omega⟩

/-- Infinite pigeonhole for two colors, without an internal finiteness claim. -/
theorem pigeonhole (f : Nat → Bool) : ∃ b, Unbounded (fun n => f n = b) := by
  classical
  by_cases ht : Unbounded (fun n => f n = true)
  · exact ⟨true,ht⟩
  · have hex : ∃ k, ∀ n, k < n → f n ≠ true := by
      apply Classical.byContradiction
      intro h
      apply ht
      intro k
      apply Classical.byContradiction
      intro hn
      exact h ⟨k,fun n hk hf => hn ⟨n,hk,hf⟩⟩
    obtain ⟨k,hk⟩ := hex
    refine ⟨false,?_⟩
    intro n
    let z := max k n + 1
    have hkz : k < z := by dsimp [z]; omega
    have hnz : n < z := by dsimp [z]; omega
    refine ⟨z,hnz,?_⟩
    cases hz : f z with
    | false => exact hz
    | true => exact False.elim (hk z hkz hz)

structure Pool where
  carrier : Nat → Prop
  unbounded : Unbounded carrier

structure Step (n : Nat) (color : List Nat → Bool) (k : Nat) (P : Pool) where
  first : Nat
  first_gt : k < first
  first_in : P.carrier first
  next : Pool
  next_sub : ∀ x, next.carrier x → P.carrier x
  next_above : ∀ x, next.carrier x → first < x
  c : Bool
  monochrome : ∀ xs : List Nat, xs.length = n → Increasing xs →
    (∀ x ∈ xs, next.carrier x) → color (first :: xs) = c

/-- Infinite Ramsey theorem for each finite arity and two colors. Proof uses
    a decreasing sequence of unbounded pools and one infinite pigeonhole
    argument. All quantifiers in this combinatorial theorem are external. -/
theorem binary_ramsey (n : Nat) (S : Nat → Prop) (hs : Unbounded S)
    (color : List Nat → Bool) :
    ∃ T : Nat → Prop, Unbounded T ∧ (∀ x, T x → S x) ∧ Homogeneous T n color := by
  classical
  induction n generalizing S color with
  | zero =>
    refine ⟨S,hs,fun _ h => h,color [],?_⟩
    intro xs hlen _ _
    cases xs with
    | nil => rfl
    | cons x xs => simp at hlen
  | succ n ih =>
    have existsStep (k : Nat) (P : Pool) : Nonempty (Step n color k P) := by
      obtain ⟨a,ha,hPa⟩ := P.unbounded k
      obtain ⟨T,hT,hsub,hhom⟩ := ih (fun x => P.carrier x ∧ a < x)
        (tail_unbounded P.unbounded a) (fun xs => color (a::xs))
      obtain ⟨b,hb⟩ := hhom
      exact ⟨⟨a,ha,hPa,⟨T,hT⟩,fun x hx => (hsub x hx).1,
        fun x hx => (hsub x hx).2,b,hb⟩⟩
    let advance (k : Nat) (P : Pool) : Step n color k P := Classical.choice (existsStep k P)
    let pools : Nat → Pool := Nat.rec ⟨S,hs⟩ (fun k P => (advance k P).next)
    let st (k : Nat) : Step n color k (pools k) := advance k (pools k)
    let a (k : Nat) : Nat := (st k).first
    let b (k : Nat) : Bool := (st k).c
    have pool_next (k : Nat) : pools (k+1) = (st k).next := rfl
    have pool_sub (i j : Nat) (hij : i ≤ j) : ∀ x, (pools j).carrier x → (pools i).carrier x := by
      induction j generalizing i with
      | zero =>
        have e : i = 0 := by omega
        subst i
        exact fun _ hx => hx
      | succ j hj =>
        intro x hx
        by_cases e : i = j+1
        · subst i; exact hx
        · have hij' : i ≤ j := by omega
          have hh : (st j).next.carrier x := by rw [← pool_next j]; exact hx
          exact hj i hij' x ((st j).next_sub x hh)
    have a_in (k : Nat) : (pools k).carrier (a k) := (st k).first_in
    have a_gt (k : Nat) : k < a k := (st k).first_gt
    have a_strict (i j : Nat) (hij : i < j) : a i < a j := by
      have hh := pool_sub (i+1) j (by omega) (a j) (a_in j)
      rw [pool_next i] at hh
      exact (st i).next_above (a j) hh
    obtain ⟨c,hc⟩ := pigeonhole b
    let T : Nat → Prop := fun x => ∃ k, b k = c ∧ x = a k
    refine ⟨T,?_,?_,c,?_⟩
    · intro k
      obtain ⟨j,hkj,hbj⟩ := hc k
      exact ⟨a j,Nat.lt_trans hkj (a_gt j),j,hbj,rfl⟩
    · intro x hx
      obtain ⟨j,_,rfl⟩ := hx
      exact pool_sub 0 j (Nat.zero_le j) (a j) (a_in j)
    · intro xs hlen hinc hmem
      cases xs with
      | nil => simp at hlen
      | cons x ys =>
        obtain ⟨k,hbk,hx⟩ := hmem x (by simp)
        have hyslen : ys.length = n := by simp at hlen; exact hlen
        have hysinc : Increasing ys := hinc.2
        have hpool : ∀ y ∈ ys, (st k).next.carrier y := by
          intro y hy
          obtain ⟨j,_,hj⟩ := hmem y (by simp [hy])
          have hxy : x < y := hinc.1 y hy
          rw [hx,hj] at hxy
          have hkj : k < j := by
            apply Classical.byContradiction
            intro hn
            have hjk : j ≤ k := by omega
            by_cases he : j = k
            · subst j; exact (Nat.lt_irrefl _) hxy
            · have hlt := a_strict j k (by omega)
              omega
          have hh := pool_sub (k+1) j (by omega) (a j) (a_in j)
          rw [pool_next k] at hh
          rw [hj]
          exact hh
        have hh := (st k).monochrome ys hyslen hysinc hpool
        change color (a k :: ys) = b k at hh
        rw [hx,hh,hbk]

/-- Simultaneously homogenize any finite list of arities and colorings. -/
theorem simultaneous (tests : List (Nat × (List Nat → Bool))) (S : Nat → Prop)
    (hs : Unbounded S) : ∃ T : Nat → Prop, Unbounded T ∧
      (∀ x, T x → S x) ∧ ∀ q ∈ tests, Homogeneous T q.1 q.2 := by
  induction tests generalizing S with
  | nil => exact ⟨S,hs,fun _ h => h,by simp⟩
  | cons q qs ih =>
    obtain ⟨P,hP,hPS,hq⟩ := binary_ramsey q.1 S hs q.2
    obtain ⟨T,hT,hTP,hqs⟩ := ih P hP
    refine ⟨T,hT,fun x hx => hPS x (hTP x hx),?_⟩
    intro r hr
    simp only [List.mem_cons] at hr
    cases hr with
    | inl e => subst r; exact restrict_homogeneous hq hTP
    | inr hm => exact hqs r hm

end Ramsey
end NFUTopos

end

section

/- NFUTopos/UltraCore.lean -/
namespace NFUTopos
universe u v

/-- Boolean-valued truth modulo a proper ultrafilter. This is an intermediate
    interface; the Mathlib bridge constructs it using the ultrafilter lemma. -/
structure UltraLarge (I : Type v) where
  large : (I → Prop) → Prop
  truth : large (fun _ => True)
  falsity : ¬ large (fun _ => False)
  mono : ∀ {P Q}, large P → (∀ i, P i → Q i) → large Q
  conj : ∀ {P Q}, large P → large Q → large (fun i => P i ∧ Q i)
  neg : ∀ P, large (fun i => ¬ P i) ↔ ¬ large P
  implication : ∀ P Q, large (fun i => P i → Q i) ↔ (large P → large Q)

namespace UltraLarge
variable {I : Type v} (L : UltraLarge I)

theorem all_large {P : I → Prop} (h : ∀ i, P i) : L.large P :=
  L.mono L.truth (fun i _ => h i)
theorem congr {P Q : I → Prop} (h : ∀ i, P i ↔ Q i) : L.large P ↔ L.large Q :=
  ⟨fun hP => L.mono hP (fun i => (h i).mp), fun hQ => L.mono hQ (fun i => (h i).mpr)⟩

/-- Finite conjunction, with no countable-completeness assumption. -/
theorem fin_conj (n : Nat) (P : Fin n → I → Prop) (h : ∀ j, L.large (P j)) :
    L.large (fun i => ∀ j, P j i) := by
  induction n with
  | zero => exact L.all_large (fun _ j => False.elim (Nat.not_lt_zero _ j.isLt))
  | succ n ih =>
    let f (j : Fin n) : Fin (n+1) := ⟨j.val,by omega⟩
    let last : Fin (n+1) := ⟨n,by omega⟩
    have hsmall := ih (fun j => P (f j)) (fun j => h (f j))
    apply L.mono (L.conj hsmall (h last))
    intro i hi j
    by_cases hj : j.val < n
    · have he : f ⟨j.val,hj⟩ = j := Fin.ext rfl
      rw [← he]
      exact hi.1 ⟨j.val,hj⟩
    · have he : j = last := Fin.ext (by dsimp [last]; omega)
      rw [he]
      exact hi.2

variable (W : Type u)
def equivalent (f g : I → W) : Prop := L.large (fun i => f i = g i)
def setoid : Setoid (I → W) where
  r := L.equivalent W
  iseqv := ⟨fun f => L.all_large (fun _ => rfl),
    fun h => L.mono h (fun _ e => e.symm),
    fun h h' => L.mono (L.conj h h') (fun _ e => e.1.trans e.2)⟩
def UP : Type (max u v) := Quotient (L.setoid W)
def ofFun (f : I → W) : L.UP W := Quotient.mk _ f

theorem ofFun_eq (f g : I → W) : L.ofFun W f = L.ofFun W g ↔ L.equivalent W f g :=
  ⟨Quotient.exact, @Quotient.sound _ (L.setoid W) f g⟩

noncomputable def repr (a : L.UP W) : I → W := Classical.choose (Quotient.exists_rep a)
theorem repr_spec (a : L.UP W) : L.ofFun W (L.repr W a) = a :=
  Classical.choose_spec (Quotient.exists_rep a)
theorem repr_equiv (f : I → W) : L.equivalent W (L.repr W (L.ofFun W f)) f :=
  (L.ofFun_eq W _ _).mp (L.repr_spec W (L.ofFun W f))

noncomputable def mem (m : I → W → W → Prop) (a b : L.UP W) : Prop :=
  L.large (fun i => m i (L.repr W a i) (L.repr W b i))

theorem mem_ofFun (m : I → W → W → Prop) (f g : I → W) :
    L.mem W m (L.ofFun W f) (L.ofFun W g) ↔ L.large (fun i => m i (f i) (g i)) := by
  have he := L.conj (L.repr_equiv W f) (L.repr_equiv W g)
  change L.large (fun i => m i (L.repr W (L.ofFun W f) i) (L.repr W (L.ofFun W g) i)) ↔ _
  constructor
  · intro h
    apply L.mono (L.conj he h)
    intro i hi
    simpa only [hi.1.1,hi.1.2] using hi.2
  · intro h
    apply L.mono (L.conj he h)
    intro i hi
    rw [hi.1.1,hi.1.2]
    exact hi.2

theorem valuation_update (v : Nat → I → W) (j : Nat) (f : I → W) :
    (fun k => L.ofFun W (update v j f k)) = update (fun k => L.ofFun W (v k)) j (L.ofFun W f) := by
  funext k
  by_cases h : k = j <;> simp [update,h]
theorem point_update (v : Nat → I → W) (j : Nat) (f : I → W) (i : I) :
    (fun k => update v j f k i) = update (fun k => v k i) j (f i) := by
  funext k
  by_cases h : k = j <;> simp [update,h]

/-- Łoś's theorem for the exact frozen pure ZF syntax. The quantified case
    uses pointwise witness choice, not any external well-foundedness of M. -/
theorem los (m : I → W → W → Prop) (z : W) (p : ZFFormula) (v : Nat → I → W) :
    p.eval (L.mem W m) (fun k => L.ofFun W (v k)) ↔
      L.large (fun i => p.eval (m i) (fun k => v k i)) := by
  classical
  induction p generalizing v with
  | eq i j => exact L.ofFun_eq W (v i) (v j)
  | mem i j => exact L.mem_ofFun W m (v i) (v j)
  | bot => exact ⟨False.elim,fun h => L.falsity h⟩
  | imp p q ip iq =>
    change (p.eval (L.mem W m) _ → q.eval (L.mem W m) _) ↔ _
    rw [ip v,iq v]
    exact (L.implication _ _).symm
  | all j p ih =>
    change (∀ a : L.UP W, p.eval (L.mem W m) (update (fun k => L.ofFun W (v k)) j a)) ↔
      L.large (fun i => ∀ a : W, p.eval (m i) (update (fun k => v k i) j a))
    have inst (f : I → W) : p.eval (L.mem W m) (update (fun k => L.ofFun W (v k)) j (L.ofFun W f)) ↔
      L.large (fun i => p.eval (m i) (update (fun k => v k i) j (f i))) := by
      have hh := ih (update v j f)
      rw [L.valuation_update W v j f] at hh
      exact hh.trans (L.congr (fun i => by rw [point_update W v j f i]))
    constructor
    · intro h
      apply Classical.byContradiction
      intro hn
      have hbad := (L.neg _).mpr hn
      let f (i : I) : W := if he : ∃ a, ¬ p.eval (m i) (update (fun k => v k i) j a)
        then Classical.choose he else z
      have hgood := (inst f).mp (h (L.ofFun W f))
      apply L.falsity
      apply L.mono (L.conj hbad hgood)
      intro i hi
      have hex : ∃ a, ¬ p.eval (m i) (update (fun k => v k i) j a) := by
        apply Classical.byContradiction
        intro hh
        apply hi.1
        intro a
        apply Classical.byContradiction
        intro ha
        exact hh ⟨a,ha⟩
      have hh : ¬ p.eval (m i) (update (fun k => v k i) j (f i)) := by
        simpa only [f,dif_pos hex] using Classical.choose_spec hex
      exact hh hi.2
    · intro h a
      rw [← L.repr_spec W a]
      apply (inst (L.repr W a)).mpr
      exact L.mono h (fun i hi => hi (L.repr W a i))

/-- Preservation of ZFC uses its exact first-order encoding; it does not
    assume that every external subset belongs to the source model. -/
theorem zfc (m : I → W → W → Prop) (z : W) (h : ∀ i, ZFCAxioms (m i)) :
    ZFCAxioms (L.mem W m) := by
  apply ZFCode.axioms_of_models ⟨L.ofFun W (fun _ => z)⟩
  intro p hp v
  let w (k : Nat) := L.repr W (v k)
  have hval : (fun k => L.ofFun W (w k)) = v := funext (fun k => L.repr_spec W (v k))
  rw [← hval]
  apply (L.los W m z p w).mpr
  exact L.all_large (fun i => ZFCode.models_of_axioms (h i) p hp (fun k => w k i))

/-- Lift a finite-arity operation, and prove its evaluation on classes. -/
noncomputable def liftOp {n : Nat} (f : I → (Fin n → W) → W) (a : Fin n → L.UP W) : L.UP W :=
  L.ofFun W (fun i => f i (fun j => L.repr W (a j) i))
theorem liftOp_ofFun {n : Nat} (f : I → (Fin n → W) → W) (a : Fin n → I → W) :
    L.liftOp W f (fun j => L.ofFun W (a j)) = L.ofFun W (fun i => f i (fun j => a j i)) := by
  apply (L.ofFun_eq W _ _).mpr
  apply L.mono (L.fin_conj n (fun j i => L.repr W (L.ofFun W (a j)) i = a j i)
    (fun j => L.repr_equiv W (a j)))
  intro i hi
  exact congrArg (f i) (funext hi)

end UltraLarge
end NFUTopos

end

section

/- NFUTopos/EMCompactness.lean -/
namespace NFUTopos
universe u v
open Filter

/-- Only the ordinary ultrafilter lemma from Mathlib is used here. All
    custom model-theory preservation statements are proved in UltraCore. -/
def UltraLarge.ofUltrafilter {I : Type v} (f : Ultrafilter I) : UltraLarge I where
  large P := ∀ᶠ i in (f : Filter I), P i
  truth := Filter.Eventually.of_forall (fun _ => True.intro)
  falsity := by
    change ¬ ((∅ : Set I) ∈ f)
    exact Ultrafilter.empty_notMem
  mono h hh := h.mono hh
  conj h h' := h.and h'
  neg P := Ultrafilter.eventually_not
  implication P Q := Ultrafilter.eventually_imp

/-- An ultrafilter extending the cofinal filter on finite lists of requirements
    (represented as Finsets). Each individual requirement is large. -/
theorem exists_cofinal_ultra (C : Type v) :
    ∃ L : UltraLarge (Finset C), ∀ c, L.large (fun s => c ∈ s) := by
  classical
  obtain ⟨f,hf⟩ := Ultrafilter.exists_le (Filter.atTop : Filter (Finset C))
  refine ⟨UltraLarge.ofUltrafilter f,?_⟩
  intro c
  change ∀ᶠ s in (f : Filter (Finset C)), c ∈ s
  have h := Filter.Eventually.filter_mono hf (Filter.eventually_ge_atTop ({c} : Finset C))
  exact h.mono (fun s hs => hs (by simp))

namespace UltraLarge
variable {I : Type v} (L : UltraLarge I) {W : Type u} (M : I → EMData W)

theorem tupleVal_class {n : Nat} (c : I → W) (a : Fin n → I → W) :
    tupleVal (L.ofFun W c) (fun j => L.ofFun W (a j)) =
    (fun k => L.ofFun W (fun i => tupleVal (c i) (fun j => a j i) k)) := by
  funext k
  by_cases h : k < n <;> simp [tupleVal,h]

/-- The pointwise Skolem functions descend to the ultrapower and still satisfy
    their existential witness laws. No additional witness axiom is assumed. -/
noncomputable def upData (z : W) : EMData (L.UP W) where
  mem := L.mem W (fun i => (M i).mem)
  fixed k := L.ofFun W (fun i => (M i).fixed k)
  inds k := L.ofFun W (fun i => (M i).inds k)
  op p j n a := L.liftOp W (fun i => (M i).op p j n) a
  witness := by
    intro p j n a h
    obtain ⟨w,hw⟩ := h
    let c : I → W := fun i => (M i).fixed 0
    let ar (k : Fin n) : I → W := L.repr W (a k)
    let v (k : Nat) : I → W := fun i => tupleVal (c i) (fun t => ar t i) k
    let f : I → W := L.repr W w
    let g : I → W := fun i => (M i).op p j n (fun t => ar t i)
    have ha : (fun k => L.ofFun W (ar k)) = a := funext (fun k => L.repr_spec W (a k))
    have hv : (fun k => L.ofFun W (v k)) = tupleVal (L.ofFun W c) a := by
      rw [← ha, L.tupleVal_class c ar]
    have hw' : p.eval (L.mem W (fun i => (M i).mem)) (fun k => L.ofFun W (update v j f k)) := by
      rw [L.valuation_update W, hv]
      change p.eval _ (update (tupleVal (L.ofFun W c) a) j (L.ofFun W f))
      rw [show L.ofFun W f = w from L.repr_spec W w]
      exact hw
    have hlarge := (L.los W (fun i => (M i).mem) z p (update v j f)).mp hw'
    have hresult : L.large (fun i => p.eval (M i).mem (fun k => update v j g k i)) := by
      apply L.mono hlarge
      intro i hi
      rw [UltraLarge.point_update W v j f i] at hi
      rw [UltraLarge.point_update W v j g i]
      exact (M i).witness p j n (fun t => ar t i) ⟨f i,hi⟩
    have hfinal := (L.los W (fun i => (M i).mem) z p (update v j g)).mpr hresult
    rw [L.valuation_update W, hv] at hfinal
    exact hfinal

/-- All finite Skolem term computations commute with taking classes. -/
theorem up_value (z : W) (s : EMTerm) :
    (L.upData M z).value s = L.ofFun W (fun i => (M i).value s) := by
  induction s with
  | fixed k => rfl
  | ind k => rfl
  | app p j n args ih =>
    change L.liftOp W (fun i => (M i).op p j n)
      (fun k => (L.upData M z).value (args k)) =
      L.ofFun W (fun i => (M i).op p j n (fun k => (M i).value (args k)))
    rw [show (fun k => (L.upData M z).value (args k)) =
      (fun k => L.ofFun W (fun i => (M i).value (args k))) from funext ih]
    exact L.liftOp_ofFun W _ _

end UltraLarge

/-- A first-order assertion about finitely many Skolem terms, with arbitrary
    free-name assignments. The formula itself has a finite variable bound. -/
structure EMConstraint where
  formula : ZFFormula
  args : Nat → EMTerm

namespace EMConstraint
 def Holds {W : Type u} (c : EMConstraint) (M : EMData W) : Prop :=
  c.formula.eval M.mem (fun k => M.value (c.args k))

 def shiftTest (k : Int) (s t : EMTerm) : EMConstraint where
  formula := ((ZFFormula.eq 0 1).iff (.eq 2 3)).conj
    ((ZFFormula.mem 0 1).iff (.mem 2 3))
  args n := if n = 0 then s else if n = 1 then t else if n = 2 then s.shift k else t.shift k

 theorem holds_shiftTest {W : Type u} (M : EMData W) (k : Int) (s t : EMTerm) :
    (shiftTest k s t).Holds M ↔
      (M.value s = M.value t ↔ M.value (s.shift k) = M.value (t.shift k)) ∧
      (M.mem (M.value s) (M.value t) ↔ M.mem (M.value (s.shift k)) (M.value (t.shift k))) := by
  simp [Holds,shiftTest]
end EMConstraint

namespace UltraLarge
variable {I : Type v} (L : UltraLarge I) {W : Type u} (M : I → EMData W)

theorem up_constraint (z : W) (c : EMConstraint) :
    c.Holds (L.upData M z) ↔ L.large (fun i => c.Holds (M i)) := by
  change c.formula.eval (L.mem W (fun i => (M i).mem))
    (fun k => (L.upData M z).value (c.args k)) ↔ _
  rw [show (fun k => (L.upData M z).value (c.args k)) =
    (fun k => L.ofFun W (fun i => (M i).value (c.args k))) from
      funext (fun k => L.up_value M z (c.args k))]
  exact L.los W (fun i => (M i).mem) z c.formula _
end UltraLarge

/-- Compactness specialized to the Skolem structures used in the proof.
    All finite fragments must have a model on the same given ambient carrier
    W, which is exactly what the Ramsey argument provides. The resulting
    model may have a different carrier. It satisfies full ZFC and every
    requirement, while retaining genuine Skolem witness functions. -/
theorem em_compactness (C : Type) (tests : C → EMConstraint) {W : Type} (z : W)
    (hfinite : ∀ s : Finset C, ∃ M : EMData W,
      ZFCAxioms M.mem ∧ ∀ c ∈ s, (tests c).Holds M) :
    ∃ V : Type, ∃ M : EMData V, ZFCAxioms M.mem ∧ ∀ c, (tests c).Holds M := by
  classical
  obtain ⟨L,hL⟩ := exists_cofinal_ultra C
  let M (s : Finset C) : EMData W := Classical.choose (hfinite s)
  have hM (s : Finset C) : ZFCAxioms (M s).mem ∧ ∀ c ∈ s, (tests c).Holds (M s) :=
    Classical.choose_spec (hfinite s)
  refine ⟨L.UP W,L.upData M z,?_,?_⟩
  · exact L.zfc W (fun s => (M s).mem) z (fun s => (hM s).1)
  · intro c
    apply (L.up_constraint M z (tests c)).mpr
    exact L.mono (hL c) (fun s hs => (hM s).2 c hs)

end NFUTopos

end

section

/- NFUTopos/EMFinite.lean -/
namespace NFUTopos
universe u

namespace EMTerm
/-- A finite symmetric interval containing every indiscernible index of a term. -/
def radius : EMTerm → Nat
  | .fixed _ => 0
  | .ind i => max i.toNat (-i).toNat
  | .app _ _ n args => Finset.univ.sup (fun a : Fin n => radius (args a))

theorem eval_agree_inds {W : Type u} (s : EMTerm) (c : Nat → W)
    (d e : Int → W) (op : (p : ZFFormula) → (i n : Nat) → (Fin n → W) → W)
    (B : Nat) (hB : s.radius ≤ B)
    (h : ∀ i : Int, -(B : Int) ≤ i → i ≤ (B : Int) → d i = e i) :
    s.eval c d op = s.eval c e op := by
  induction s with
  | fixed i => rfl
  | ind i =>
    change d i = e i
    simp only [radius, max_le_iff] at hB
    exact h i (by omega) (by omega)
  | app p i n args ih =>
    change op p i n (fun a => (args a).eval c d op) =
      op p i n (fun a => (args a).eval c e op)
    congr 1
    funext a
    apply ih a
    exact le_trans (Finset.le_sup (f := fun a : Fin n => (args a).radius)
      (Finset.mem_univ a)) hB

theorem eval_shift {W : Type u} (s : EMTerm) (c : Nat → W)
    (d : Int → W) (op : (p : ZFFormula) → (i n : Nat) → (Fin n → W) → W) (k : Int) :
    (s.shift k).eval c d op = s.eval c (fun i => d (i+k)) op := by
  induction s with
  | fixed i => rfl
  | ind i => rfl
  | app p i n args ih =>
    change op p i n (fun a => ((args a).shift k).eval c d op) =
      op p i n (fun a => (args a).eval c (fun i => d (i+k)) op)
    exact congrArg (op p i n) (funext ih)
end EMTerm

namespace Ramsey
/-- Explicit finite windows; avoids depending on a sorting API. -/
def window (f : Nat → Nat) (a : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => f a :: window f (a+1) n

def lookup : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n+1 => lookup xs n

@[simp] theorem window_length (f : Nat → Nat) (a n : Nat) :
    (window f a n).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [window, ih]

theorem lookup_window (f : Nat → Nat) (a n k : Nat) (hk : k < n) :
    lookup (window f a n) k = f (a+k) := by
  induction n generalizing a k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp [window,lookup]
    | succ k =>
      change lookup (window f (a+1) n) k = f (a+(k+1))
      rw [ih (a+1) k (by omega)]
      congr 1 <;> omega

theorem window_mem (f : Nat → Nat) (a n x : Nat) (h : x ∈ window f a n) :
    ∃ k, k < n ∧ x = f (a+k) := by
  induction n generalizing a with
  | zero => simp [window] at h
  | succ n ih =>
    simp only [window, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨0, by omega, by simpa using h⟩
    · obtain ⟨k,hk,he⟩ := ih (a+1) h
      exact ⟨k+1,by omega,by simpa [Nat.add_assoc,Nat.add_comm 1 k] using he⟩

theorem window_inc (f : Nat → Nat) (hf : ∀ a b, a < b → f a < f b)
    (a n : Nat) : Increasing (window f a n) := by
  induction n generalizing a with
  | zero => trivial
  | succ n ih =>
    refine ⟨?_,ih (a+1)⟩
    intro y hy
    obtain ⟨k,_,rfl⟩ := window_mem f (a+1) n y hy
    exact hf _ _ (by omega)

/-- Enumerate an unbounded subset by an externally increasing sequence. -/
theorem exists_sequence {S : Nat → Prop} (h : Unbounded S) :
    ∃ f : Nat → Nat, (∀ i, S (f i)) ∧ ∀ i j, i < j → f i < f j := by
  classical
  let next (k : Nat) := Classical.choose (h k)
  have hn (k : Nat) : k < next k ∧ S (next k) := Classical.choose_spec (h k)
  let f : Nat → Nat := Nat.rec (next 0) (fun _ x => next x)
  have step (i : Nat) : f i < f (i+1) := (hn (f i)).1
  refine ⟨f,?_,?_⟩
  · intro i
    cases i with
    | zero => exact (hn 0).2
    | succ i => exact (hn (f i)).2
  · intro i j hij
    induction j generalizing i with
    | zero => omega
    | succ j ih =>
      by_cases he : i = j
      · subst i; exact step j
      · exact Nat.lt_trans (ih i (by omega)) (step j)
end Ramsey

/-- A finite list of atomic shift tests, before any choice of constants. -/
structure AtomicShift where
  k : Int
  s : EMTerm
  t : EMTerm

namespace AtomicShift

def radius (q : AtomicShift) : Nat :=
  max (max q.k.toNat (-q.k).toNat) (max q.s.radius q.t.radius)

def test (q : AtomicShift) : EMConstraint := EMConstraint.shiftTest q.k q.s q.t

def testsRadius : List AtomicShift → Nat
  | [] => 0
  | q :: qs => max q.radius (testsRadius qs)

theorem radius_le_of_mem (q : AtomicShift) (qs : List AtomicShift) (h : q ∈ qs) :
    q.radius ≤ testsRadius qs := by
  induction qs with
  | nil => simp at h
  | cons a as ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

/-- Color a window by one atomic comparison of the same two terms. -/
noncomputable def color {W : Type u} (M : EMData W) (seed : Nat → W)
    (B : Nat) (q : AtomicShift) (membership : Bool) (xs : List Nat) : Bool := by
  classical
  let d (i : Int) := seed (Ramsey.lookup xs (i + (B : Int)).toNat)
  let a := q.s.eval M.fixed d M.op
  let b := q.t.eval M.fixed d M.op
  exact if membership then decide (M.mem a b) else decide (a = b)

noncomputable def colors {W : Type u} (M : EMData W) (seed : Nat → W) (B : Nat)
    (qs : List AtomicShift) : List (Nat × (List Nat → Bool)) :=
  qs.flatMap (fun q => [(2*B+1,color M seed B q false), (2*B+1,color M seed B q true)])

/-- The same Skolem functions remain witness functions when we only change
    indiscernible constants. -/
def reassign {W : Type u} (M : EMData W) (d : Int → W) : EMData W :=
  { M with inds := d }

/-- Finite realization of every atomic shift test. The original membership
    relation, fixed constants and Skolem functions are unchanged. The relevant
    assigned indiscernibles come from a finite portion of an increasing seed.
    Additional order requirements can therefore be handled on the same seed. -/
theorem realize {W : Type u} (M : EMData W) (seed : Nat → W) (qs : List AtomicShift) :
    ∃ f : Nat → Nat, (∀ i j, i < j → f i < f j) ∧
      let B := testsRadius qs
      let N := reassign M (fun i => seed (f (i + (2*(B : Int))).toNat))
      ∀ q ∈ qs, q.test.Holds N := by
  classical
  let B := testsRadius qs
  let cs := colors M seed B qs
  have hun : Ramsey.Unbounded (fun _ => True) := fun k => ⟨k+1,by omega,trivial⟩
  obtain ⟨T,hT,_,hcs⟩ := Ramsey.simultaneous cs (fun _ => True) hun
  obtain ⟨f,hf,hinc⟩ := Ramsey.exists_sequence hT
  refine ⟨f,hinc,?_⟩
  dsimp only
  intro q hq
  have hb := radius_le_of_mem q qs hq
  have hsb : q.s.radius ≤ B := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hb
  have htb : q.t.radius ≤ B := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hb
  have hkb : max q.k.toNat (-q.k).toNat ≤ B := le_trans (le_max_left _ _) hb
  have hk1 : -(B : Int) ≤ q.k := by omega
  have hk2 : q.k ≤ (B : Int) := by omega
  let d (i : Int) := seed (f (i + (2*(B : Int))).toNat)
  let l := Ramsey.window f B (2*B+1)
  let r := Ramsey.window f ((B : Int)+q.k).toNat (2*B+1)
  let dl (i : Int) := seed (Ramsey.lookup l (i+(B : Int)).toNat)
  let dr (i : Int) := seed (Ramsey.lookup r (i+(B : Int)).toNat)
  have hleft (i : Int) (hi : -(B : Int) ≤ i) (hi' : i ≤ (B : Int)) : d i = dl i := by
    dsimp [d,dl,l]
    rw [Ramsey.lookup_window _ _ _ _ (by omega)]
    congr 2 <;> omega
  have hright (i : Int) (hi : -(B : Int) ≤ i) (hi' : i ≤ (B : Int)) : d (i+q.k) = dr i := by
    dsimp [d,dr,r]
    rw [Ramsey.lookup_window _ _ _ _ (by omega)]
    congr 2 <;> omega
  have hsl := q.s.eval_agree_inds M.fixed d dl M.op B hsb hleft
  have htl := q.t.eval_agree_inds M.fixed d dl M.op B htb hleft
  have hsr := q.s.eval_agree_inds M.fixed (fun i => d (i+q.k)) dr M.op B hsb hright
  have htr := q.t.eval_agree_inds M.fixed (fun i => d (i+q.k)) dr M.op B htb hright
  have same (m : Bool) : color M seed B q m l = color M seed B q m r := by
    have hm : (2*B+1,color M seed B q m) ∈ cs := by
      dsimp [cs,colors]
      apply List.mem_flatMap.mpr
      refine ⟨q,hq,?_⟩
      cases m <;> simp
    obtain ⟨b,hb⟩ := hcs _ hm
    have hl : ∀ x ∈ l, T x := by
      intro x hx
      obtain ⟨k,_,rfl⟩ := Ramsey.window_mem f B (2*B+1) x hx
      exact hf _
    have hr : ∀ x ∈ r, T x := by
      intro x hx
      obtain ⟨k,_,rfl⟩ := Ramsey.window_mem f ((B : Int)+q.k).toNat (2*B+1) x hx
      exact hf _
    exact (hb l (Ramsey.window_length _ _ _) (Ramsey.window_inc f hinc _ _) hl).trans
      (hb r (Ramsey.window_length _ _ _) (Ramsey.window_inc f hinc _ _) hr).symm
  apply (EMConstraint.holds_shiftTest (reassign M d) q.k q.s q.t).mpr
  change (q.s.eval M.fixed d M.op = q.t.eval M.fixed d M.op ↔
      (q.s.shift q.k).eval M.fixed d M.op = (q.t.shift q.k).eval M.fixed d M.op) ∧
    (M.mem (q.s.eval M.fixed d M.op) (q.t.eval M.fixed d M.op) ↔
      M.mem ((q.s.shift q.k).eval M.fixed d M.op) ((q.t.shift q.k).eval M.fixed d M.op))
  rw [q.s.eval_shift, q.t.eval_shift,hsl,htl,hsr,htr]
  constructor
  · have hh := same false
    change decide (q.s.eval M.fixed dl M.op = q.t.eval M.fixed dl M.op) =
      decide (q.s.eval M.fixed dr M.op = q.t.eval M.fixed dr M.op) at hh
    constructor <;> intro h <;> by_contra hn <;> simp_all
  · have hh := same true
    change decide (M.mem (q.s.eval M.fixed dl M.op) (q.t.eval M.fixed dl M.op)) =
      decide (M.mem (q.s.eval M.fixed dr M.op) (q.t.eval M.fixed dr M.op)) at hh
    constructor <;> intro h <;> by_contra hn <;> simp_all
end AtomicShift
end NFUTopos

namespace NFUTopos
universe u

/-- Requirements for the combined Ehrenfeucht--Mostowski construction.
    The source model must supply arbitrarily good fixed parameters and an
    increasing seed for the requested unary and binary first-order tests. -/
inductive EMRequirement (C A B : Type) where
  | shift : AtomicShift → EMRequirement C A B
  | fixed : C → EMRequirement C A B
  | unary : A → Int → EMRequirement C A B
  | binary : B → (i j : Int) → i < j → EMRequirement C A B

namespace EMRequirement
variable {C A B : Type}

def fixedTest (p : ZFFormula) : EMConstraint := ⟨p, EMTerm.fixed⟩
def unaryTest (p : ZFFormula) (i : Int) : EMConstraint :=
  ⟨p,fun k => if k = 0 then .ind i else .fixed k⟩
def binaryTest (p : ZFFormula) (i j : Int) : EMConstraint :=
  ⟨p,fun k => if k = 0 then .ind i else if k = 1 then .ind j else .fixed k⟩

def test (pc : C → ZFFormula) (pa : A → ZFFormula) (pb : B → ZFFormula) :
    EMRequirement C A B → EMConstraint
  | .shift q => q.test
  | .fixed c => fixedTest (pc c)
  | .unary a i => unaryTest (pa a) i
  | .binary b i j _ => binaryTest (pb b) i j

/-- Dummy shift tests contribute indices to the radius without imposing any
    extra condition (their shift is zero). This permits a single global
    assignment for the finite list, including order requirements. -/
def radiusTests : EMRequirement C A B → List AtomicShift
  | .shift q => [q]
  | .fixed _ => []
  | .unary _ i => [⟨0,.ind i,.ind i⟩]
  | .binary _ i j _ => [⟨0,.ind i,.ind j⟩]

def radiusList (rs : List (EMRequirement C A B)) : List AtomicShift :=
  rs.flatMap radiusTests

theorem radius_member (rs : List (EMRequirement C A B)) (r : EMRequirement C A B)
    (hr : r ∈ rs) (q : AtomicShift) (hq : q ∈ r.radiusTests) : q ∈ radiusList rs := by
  exact List.mem_flatMap.mpr ⟨r,hr,hq⟩

theorem index_bounds {i j : Int} {R : Nat}
    (h : (AtomicShift.mk 0 (.ind i) (.ind j)).radius ≤ R) :
    (-(R : Int) ≤ i ∧ i ≤ (R : Int)) ∧ (-(R : Int) ≤ j ∧ j ≤ (R : Int)) := by
  simp only [AtomicShift.radius,EMTerm.radius,max_le_iff] at h
  rcases h with ⟨_,⟨⟨hi,hi'⟩,⟨hj,hj'⟩⟩⟩
  exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩

/-- Finite realization with simultaneous fixed, unary and ordered binary
    tests. The explicit input consists of tests satisfied on the seed, not
    shift invariance. In particular the latter is obtained by Ramsey. -/
theorem combined_finite {W : Type u} (M : EMData W) (seed : Nat → W)
    (pc : C → ZFFormula) (pa : A → ZFFormula) (pb : B → ZFFormula)
    (rs : List (EMRequirement C A B))
    (hc : ∀ c, EMRequirement.fixed c ∈ rs → (pc c).eval M.mem M.fixed)
    (ha : ∀ a i, EMRequirement.unary a i ∈ rs → ∀ n,
      (pa a).eval M.mem (fun k => if k = 0 then seed n else M.fixed k))
    (hb : ∀ b i j (h : i < j), EMRequirement.binary b i j h ∈ rs → ∀ n l, n < l →
      (pb b).eval M.mem (fun k => if k = 0 then seed n else if k = 1 then seed l else M.fixed k)) :
    ∃ N : EMData W, N.mem = M.mem ∧ N.fixed = M.fixed ∧
      ∀ r ∈ rs, (test pc pa pb r).Holds N := by
  classical
  let qs := radiusList rs
  let R := AtomicShift.testsRadius qs
  obtain ⟨f,hinc,hf⟩ := AtomicShift.realize M seed qs
  let d (i : Int) := seed (f (i + (2*(R : Int))).toNat)
  let N := AtomicShift.reassign M d
  refine ⟨N,rfl,rfl,?_⟩
  intro r hr
  cases r with
  | shift q =>
    exact hf q (radius_member rs (.shift q) hr q (by simp [radiusTests]))
  | fixed c =>
    exact hc c hr
  | unary a i =>
    have h := ha a i hr (f (i+(2*(R : Int))).toNat)
    change (pa a).eval M.mem (fun k => if k = 0 then d i else M.fixed k) at h
    have he : (fun k => N.value ((unaryTest (pa a) i).args k)) =
        (fun k => if k = 0 then d i else M.fixed k) := by
      funext k
      by_cases hk : k = 0 <;> simp [unaryTest,hk,N,AtomicShift.reassign,EMData.value,EMTerm.eval]
    change (pa a).eval M.mem (fun k => N.value ((unaryTest (pa a) i).args k))
    rw [he]
    exact h
  | binary b i j hij =>
    have hm := radius_member rs (.binary b i j hij) hr ⟨0,.ind i,.ind j⟩ (by simp [radiusTests])
    have hs := AtomicShift.radius_le_of_mem ⟨0,.ind i,.ind j⟩ qs hm
    have hbd := index_bounds hs
    have hlt : (i+(2*(R : Int))).toNat < (j+(2*(R : Int))).toNat := by
      rcases hbd with ⟨⟨hi,hi'⟩,⟨hj,hj'⟩⟩
      omega
    have hh := hb b i j hij hr _ _ (hinc _ _ hlt)
    have he : (fun k => N.value ((binaryTest (pb b) i j).args k)) =
        (fun k => if k = 0 then d i else if k = 1 then d j else M.fixed k) := by
      funext k
      by_cases hk : k = 0
      · simp [binaryTest,hk,N,AtomicShift.reassign,EMData.value,EMTerm.eval]
      · by_cases hk' : k = 1 <;> simp [binaryTest,hk,hk',N,AtomicShift.reassign,EMData.value,EMTerm.eval]
    change (pb b).eval M.mem (fun k => N.value ((binaryTest (pb b) i j).args k))
    rw [he]
    exact hh

/-- The generic EM model-existence bridge. Fixed/unary/binary formulas are
    arbitrary pure first-order formulas. The only remaining source-side
    obligation is a seed satisfying each finite set of non-shift tests.
    No indiscernibility or automorphism is assumed of that seed. -/
theorem combined_compactness {W : Type} (m : W → W → Prop) (hz : ZFCAxioms m) (z : W)
    (pc : C → ZFFormula) (pa : A → ZFFormula) (pb : B → ZFFormula)
    (seed_exists : ∀ rs : List (EMRequirement C A B), ∃ (fixed : Nat → W) (seed : Nat → W),
      (∀ c, EMRequirement.fixed c ∈ rs → (pc c).eval m fixed) ∧
      (∀ a i, EMRequirement.unary a i ∈ rs → ∀ n,
        (pa a).eval m (fun k => if k = 0 then seed n else fixed k)) ∧
      (∀ b i j (h : i < j), EMRequirement.binary b i j h ∈ rs → ∀ n l, n < l →
        (pb b).eval m (fun k => if k = 0 then seed n else if k = 1 then seed l else fixed k))) :
    ∃ V : Type, ∃ M : EMData V, ZFCAxioms M.mem ∧ M.ShiftInvariant ∧
      (∀ c, (fixedTest (pc c)).Holds M) ∧
      (∀ a i, (unaryTest (pa a) i).Holds M) ∧
      (∀ b i j, i < j → (binaryTest (pb b) i j).Holds M) := by
  classical
  have hfinite (s : Finset (EMRequirement C A B)) : ∃ M : EMData W,
      ZFCAxioms M.mem ∧ ∀ r ∈ s, (test pc pa pb r).Holds M := by
    let rs := s.toList
    obtain ⟨fixed,seed,hc,ha,hb⟩ := seed_exists rs
    let M : EMData W := {
      mem := m
      fixed := fixed
      inds := fun _ => z
      op := chooseSkolem m (fixed 0)
      witness := chooseSkolem_spec m (fixed 0) }
    obtain ⟨N,hN,_,h⟩ := combined_finite M seed pc pa pb rs hc ha hb
    refine ⟨N,?_,?_⟩
    · rw [hN]; exact hz
    · intro r hr
      exact h r (by simpa [rs] using hr)
  obtain ⟨V,M,hM,hall⟩ := em_compactness (EMRequirement C A B) (test pc pa pb) z hfinite
  refine ⟨V,M,hM,?_,?_,?_,?_⟩
  · intro k s t
    exact (EMConstraint.holds_shiftTest M k s t).mp (hall (.shift ⟨k,s,t⟩))
  · intro c; exact hall (.fixed c)
  · intro a i; exact hall (.unary a i)
  · intro b i j h; exact hall (.binary b i j h)
end EMRequirement
end NFUTopos

end

section

/- NFUTopos/ZFCNatural.lean -/
namespace NFUTopos
universe u

namespace ZFNatural
variable {W : Type u} (m : W → W → Prop)

def IsEmpty (x : W) : Prop := ∀ z, ¬ m z x
def IsSucc (x y : W) : Prop := ∀ z, m z y ↔ m z x ∨ z = x
def IsInductive (a : W) : Prop :=
  (∃ e, m e a ∧ IsEmpty m e) ∧ ∀ x, m x a → ∃ y, m y a ∧ IsSucc m x y
def IsOmega (a : W) : Prop := IsInductive m a ∧
  ∀ b, IsInductive m b → ∀ x, m x a → m x b

-- Fixed variable names for a standalone formula. The only free name is 0.
def inductiveCode : ZFFormula :=
  (ZFFormula.ex 1 ((ZFFormula.mem 1 0).conj (.all 2 ((.mem 2 1 : ZFFormula).neg)))).conj
  (.all 1 (.imp (.mem 1 0) (ZFFormula.ex 2 ((ZFFormula.mem 2 0).conj
    (.all 3 ((.mem 3 2 : ZFFormula).iff ((.mem 3 1 : ZFFormula).disj (.eq 3 1))))))))

@[simp] theorem eval_inductiveCode (v : Nat → W) :
    inductiveCode.eval m v ↔ IsInductive m (v 0) := by
  simp [inductiveCode,IsInductive,IsEmpty,IsSucc,update]

-- Name 0 is the test element. Name 4 is a quantified candidate inductive
-- set; inst1 performs capture-free substitution into inductiveCode.
def allInductiveCode : ZFFormula :=
  .all 4 (.imp (ZFCode.inst1 inductiveCode 0 4) (.mem 0 4))

@[simp] theorem eval_allInductiveCode (v : Nat → W) :
    allInductiveCode.eval m v ↔ ∀ b, IsInductive m b → m (v 0) b := by
  simp [allInductiveCode,update]

-- The second conjunct says that a set is included in every inductive set.
def omegaCode : ZFFormula := inductiveCode.conj
  (.all 1 (.imp (ZFCode.inst1 inductiveCode 0 1)
    (.all 2 (.imp (.mem 2 0) (.mem 2 1)))))

@[simp] theorem eval_omegaCode (v : Nat → W) :
    omegaCode.eval m v ↔ IsOmega m (v 0) := by
  simp [omegaCode,IsOmega,update]

variable {m}

theorem empty_unique (h : ZFCAxioms m) {x y : W}
    (hx : IsEmpty m x) (hy : IsEmpty m y) : x = y := by
  apply h.extensionality
  intro z
  exact ⟨fun h => False.elim (hx z h),fun h => False.elim (hy z h)⟩

theorem succ_unique (h : ZFCAxioms m) {x y z : W}
    (hy : IsSucc m x y) (hz : IsSucc m x z) : y = z := by
  apply h.extensionality
  intro a
  exact (hy a).trans (hz a).symm

theorem succ_exists (h : ZFCAxioms m) (x : W) : ∃ y, IsSucc m x y := by
  obtain ⟨s,hs⟩ := h.pairing x x
  obtain ⟨a,ha⟩ := h.pairing x s
  obtain ⟨y,hy⟩ := h.union a
  refine ⟨y,?_⟩
  intro z
  constructor
  · intro hz
    obtain ⟨u,hu,hzu⟩ := (hy z).mp hz
    rcases (ha u).mp hu with rfl | rfl
    · exact Or.inl hzu
    · exact Or.inr (by simpa using (hs z).mp hzu)
  · intro hz
    apply (hy z).mpr
    rcases hz with hz | rfl
    · exact ⟨x,(ha x).mpr (Or.inl rfl),hz⟩
    · exact ⟨s,(ha s).mpr (Or.inr rfl),(hs z).mpr (Or.inl rfl)⟩

theorem no_self_mem (h : ZFCAxioms m) (x : W) : ¬ m x x := by
  intro hx
  obtain ⟨s,hs⟩ := h.pairing x x
  have hxS : m x s := (hs x).mpr (Or.inl rfl)
  obtain ⟨y,hy,hymin⟩ := h.foundation s ⟨x,hxS⟩
  have e : y = x := by simpa using (hs y).mp hy
  subst y
  exact hymin x hx hxS

/-- The least inductive set is obtained by a single actual pure-formula
    Separation instance, not by unrestricted external separation. -/
theorem omega_exists (h : ZFCAxioms m) : ∃ a, IsOmega m a := by
  obtain ⟨I,hI⟩ := h.infinity
  have hi : IsInductive m I := hI
  obtain ⟨O,hO⟩ := h.separation allInductiveCode (fun _ => I) 0 I
  have ho (x : W) : m x O ↔ m x I ∧ ∀ b, IsInductive m b → m x b := by
    simpa [update] using hO x
  obtain ⟨e,he,hee⟩ := hi.1
  have hE (b : W) (hb : IsInductive m b) : m e b := by
    obtain ⟨f,hf,hfe⟩ := hb.1
    rw [empty_unique h hee hfe]
    exact hf
  have hind : IsInductive m O := by
    refine ⟨⟨e,(ho e).mpr ⟨he,hE⟩,hee⟩,?_⟩
    intro x hx
    have hxI := (ho x).mp hx
    obtain ⟨y,hy,hys⟩ := hi.2 x hxI.1
    refine ⟨y,(ho y).mpr ⟨hy,?_⟩,hys⟩
    intro b hb
    obtain ⟨z,hz,hzs⟩ := hb.2 x (hxI.2 b hb)
    rw [succ_unique h hys hzs]
    exact hz
  exact ⟨O,hind,fun b hb x hx => ((ho x).mp hx).2 b hb⟩

theorem omega_unique (h : ZFCAxioms m) {a b : W}
    (ha : IsOmega m a) (hb : IsOmega m b) : a = b := by
  apply h.extensionality
  intro x
  exact ⟨ha.2 b hb.1 x,hb.2 a ha.1 x⟩

/-- Standard numerals in an arbitrary (possibly externally ill-founded)
    model of ZFC, constructed by external recursion. -/
noncomputable def zero (h : ZFCAxioms m) : W := Classical.choose h.empty
noncomputable def succ (h : ZFCAxioms m) (x : W) : W := Classical.choose (succ_exists h x)
noncomputable def numeral (h : ZFCAxioms m) : Nat → W :=
  Nat.rec (zero h) (fun _ x => succ h x)

theorem zero_spec (h : ZFCAxioms m) : IsEmpty m (zero h) := Classical.choose_spec h.empty
theorem succ_spec (h : ZFCAxioms m) (x : W) : IsSucc m x (succ h x) :=
  Classical.choose_spec (succ_exists h x)

@[simp] theorem numeral_zero (h : ZFCAxioms m) : numeral h 0 = zero h := rfl
@[simp] theorem numeral_succ (h : ZFCAxioms m) (n : Nat) : numeral h (n+1) = succ h (numeral h n) := rfl

theorem numeral_in_inductive (h : ZFCAxioms m) {a : W} (ha : IsInductive m a) (n : Nat) :
    m (numeral h n) a := by
  induction n with
  | zero =>
    obtain ⟨e,he,hee⟩ := ha.1
    rw [numeral_zero,empty_unique h (zero_spec h) hee]
    exact he
  | succ n ih =>
    obtain ⟨s,hs,hss⟩ := ha.2 _ ih
    rw [numeral_succ,succ_unique h (succ_spec h _) hss]
    exact hs

theorem numeral_mem (h : ZFCAxioms m) (i j : Nat) (hij : i < j) :
    m (numeral h i) (numeral h j) := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    rw [numeral_succ]
    apply (succ_spec h _ _).mpr
    by_cases e : i = j
    · exact Or.inr (congrArg (numeral h) e)
    · exact Or.inl (ih i (by omega))

theorem numeral_injective (h : ZFCAxioms m) : Function.Injective (numeral h) := by
  intro i j he
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hm := numeral_mem h i j hij
    rw [he] at hm
    exact no_self_mem h _ hm
  · have hm := numeral_mem h j i hji
    rw [he] at hm
    exact no_self_mem h _ hm

/-- Arbitrarily large finite fragments of the omega-nonstandardness condition
    are already realizable in every ZFC model. -/
theorem finite_nonstandard_seed (h : ZFCAxioms m) (ns : Finset Nat) :
    ∃ O c, IsOmega m O ∧ m c O ∧ ∀ n ∈ ns, c ≠ numeral h n := by
  obtain ⟨O,hO⟩ := omega_exists h
  let k := ns.sup id + 1
  refine ⟨O,numeral h k,hO,numeral_in_inductive h hO.1 k,?_⟩
  intro n hn he
  have hh : n ≤ ns.sup id := Finset.le_sup (f := id) hn
  have eq := numeral_injective h he
  omega

end ZFNatural
end NFUTopos

namespace NFUTopos
namespace ZFNatural

/-- Fixed slots 1 and 2 name the nonstandard marker and omega; slot n+3
    names the n-th standard numeral. Slot 0 is the Skolem default. -/
inductive MarkerTest where
  | omega
  | member
  | zero
  | step : Nat → MarkerTest
  | avoid : Nat → MarkerTest

def markerCode : MarkerTest → ZFFormula
  | .omega => ZFCode.inst1 omegaCode 0 2
  | .member => .mem 1 2
  | .zero => .all 0 ((.mem 0 3 : ZFFormula).neg)
  | .step n => .all 0 ((.mem 0 (n+4) : ZFFormula).iff
      ((.mem 0 (n+3) : ZFFormula).disj (.eq 0 (n+3))))
  | .avoid n => (.eq 1 (n+3) : ZFFormula).neg

abbrev MarkerReq := EMRequirement MarkerTest _root_.Empty Unit

def noUnary (x : _root_.Empty) : ZFFormula := nomatch x
def chainCode (_ : Unit) : ZFFormula := .mem 0 1

noncomputable def markerVal {W : Type} {m : W → W → Prop} (h : ZFCAxioms m) (O c : W) : Nat → W :=
  fun k => if k = 1 then c else if k = 2 then O else numeral h (k-3)

@[simp] theorem markerVal_one {W : Type} {m : W → W → Prop} (h : ZFCAxioms m) (O c : W) :
    markerVal h O c 1 = c := by simp [markerVal]
@[simp] theorem markerVal_two {W : Type} {m : W → W → Prop} (h : ZFCAxioms m) (O c : W) :
    markerVal h O c 2 = O := by simp [markerVal]
@[simp] theorem markerVal_num {W : Type} {m : W → W → Prop} (h : ZFCAxioms m) (O c : W) (n : Nat) :
    markerVal h O c (n+3) = numeral h n := by
  have h1 : n+3 ≠ 1 := by omega
  have h2 : n+3 ≠ 2 := by omega
  simp [markerVal,h1,h2]

def avoidIndices : List MarkerReq → List Nat
  | [] => []
  | .fixed (.avoid n) :: rs => n :: avoidIndices rs
  | _ :: rs => avoidIndices rs

theorem avoidIndices_mem (rs : List MarkerReq) (n : Nat)
    (h : EMRequirement.fixed (.avoid n) ∈ rs) : n ∈ avoidIndices rs := by
  induction rs with
  | nil => simp at h
  | cons r rs ih =>
    simp only [List.mem_cons] at h
    rcases h with h | h
    · subst r; simp [avoidIndices]
    · have hh := ih h
      cases r with
      | shift q => exact hh
      | unary a i => exact hh
      | binary b i j hij => exact hh
      | fixed c => cases c <;> simp_all [avoidIndices]

/-- A full finite witness construction for nonstandard omega and an ordered
    membership chain. The chain here consists of standard finite ordinals;
    replacing it by spaced infinite limit ordinals is still necessary for
    the target rank construction. -/
theorem marker_seed_exists {W : Type} {m : W → W → Prop} (h : ZFCAxioms m)
    (rs : List MarkerReq) : ∃ (fixed : Nat → W) (seed : Nat → W),
      (∀ c, EMRequirement.fixed c ∈ rs → (markerCode c).eval m fixed) ∧
      (∀ a i, EMRequirement.unary a i ∈ rs → ∀ n,
        (noUnary a).eval m (fun k => if k = 0 then seed n else fixed k)) ∧
      (∀ b i j (hh : i < j), EMRequirement.binary b i j hh ∈ rs → ∀ n l, n < l →
        (chainCode b).eval m (fun k => if k = 0 then seed n else if k = 1 then seed l else fixed k)) := by
  classical
  obtain ⟨O,c,hO,hc,havoid⟩ := finite_nonstandard_seed h (avoidIndices rs).toFinset
  let v := markerVal h O c
  refine ⟨v,numeral h,?_,?_,?_⟩
  · intro t ht
    cases t with
    | omega => simpa [markerCode,v,update] using hO
    | member => simpa [markerCode,v] using hc
    | zero => simpa [markerCode,v,update,IsEmpty] using zero_spec h
    | step n =>
      have h3 : n+3 ≠ 0 := by omega
      have h4 : n+4 ≠ 0 := by omega
      have he : n+4 = (n+1)+3 := by omega
      simpa [markerCode,v,update,h3,h4,he,IsSucc] using succ_spec h (numeral h n)
    | avoid n =>
      have hn := avoidIndices_mem rs n ht
      have hh := havoid n (by simpa using hn)
      simpa [markerCode,v] using hh
  · intro a
    exact nomatch a
  · intro b i j hij hb n l hnl
    simpa [chainCode] using numeral_mem h n l hnl

/-- A concrete consequence of the combined compactness theorem: a model of
    ZFC with nonstandard omega and a membership-shifting term automorphism
    can be obtained from any source ZFC model, at the model-existence level.
    This does NOT yet give the required spacing of infinite limit ordinals. -/
theorem exists_marker_shift_hull (h : HasZFCModel) :
    ∃ V : Type, ∃ (M : EMData V), ZFCAxioms M.hmem ∧
      M.ShiftInvariant ∧
      (∀ t, (EMRequirement.fixedTest (markerCode t)).Holds M) ∧
      (∀ i j, i < j → M.hmem (M.indIn i) (M.indIn j)) := by
  classical
  obtain ⟨W,m,hm⟩ := h
  let z := Classical.choice hm.nonempty
  obtain ⟨V,M,hM,hs,hfixed,_,hchain⟩ :=
    EMRequirement.combined_compactness m hm z markerCode noUnary chainCode (marker_seed_exists hm)
  refine ⟨V,M,M.hull_zfc hM,hs,hfixed,?_⟩
  intro i j hij
  have hh := hchain () i j hij
  simpa [EMRequirement.binaryTest,EMConstraint.Holds,chainCode,EMData.hmem,EMData.indIn,EMData.termIn] using hh

end ZFNatural
end NFUTopos

namespace NFUTopos
namespace ZFNatural

/-- Move fixed-constant requirements to the elementary hull. -/
theorem marker_hull_eval {W : Type} (M : EMData W)
    (h : ∀ t, (EMRequirement.fixedTest (markerCode t)).Holds M) (t : MarkerTest) :
    (markerCode t).eval M.hmem M.fixedIn := by
  apply (M.elementary _ _).mpr
  exact h t

/-- The fixed numeral slots are the actual standard numerals of the hull,
    not arbitrary constants allowed to repeat or denote nonstandard numbers. -/
theorem marker_slots {W : Type} (M : EMData W) (hZ : ZFCAxioms M.hmem)
    (h : ∀ t, (EMRequirement.fixedTest (markerCode t)).Holds M) (n : Nat) :
    M.fixedIn (n+3) = numeral hZ n := by
  induction n with
  | zero =>
    apply empty_unique hZ
    · have he := marker_hull_eval M h .zero
      simpa [markerCode,update,IsEmpty] using he
    · exact zero_spec hZ
  | succ n ih =>
    have hs := marker_hull_eval M h (.step n)
    have h3 : n+3 ≠ 0 := by omega
    have h4 : n+4 ≠ 0 := by omega
    have he : n+4 = (n+1)+3 := by omega
    have hstep : IsSucc M.hmem (M.fixedIn (n+3)) (M.fixedIn ((n+1)+3)) := by
      simpa [markerCode,update,IsSucc,h3,h4,he] using hs
    rw [ih] at hstep
    exact succ_unique hZ hstep (succ_spec hZ _)

/-- Nonstandard omega and a nonidentity membership automorphism, now without
    assuming any shift-invariance or marker hypothesis at the input.
    This is strictly weaker than the rank-spaced model required by the final
    target. The statement uses the actual least inductive set of the model. -/
theorem exists_nonstandard_automorphism (h : HasZFCModel) :
    ∃ W : Type, ∃ m : W → W → Prop, ∃ hZ : ZFCAxioms m,
      ∃ j : EMData.MemAutomorphism W m, ∃ O c : W,
      IsOmega m O ∧ m c O ∧ (∀ n, c ≠ numeral hZ n) ∧ j.toFun c = c ∧
      (∃ x, m (j.toFun x) x) := by
  obtain ⟨V,M,hZ,hS,hF,hC⟩ := exists_marker_shift_hull h
  let j := M.automorphism hS (-1)
  refine ⟨M.Hull,M.hmem,hZ,j,M.fixedIn 2,M.fixedIn 1,?_,?_,?_,?_,?_⟩
  · have hh := marker_hull_eval M hF .omega
    simpa [markerCode,update] using hh
  · exact marker_hull_eval M hF .member
  · intro n hn
    have hh := marker_hull_eval M hF (.avoid n)
    change M.fixedIn 1 ≠ M.fixedIn (n+3) at hh
    rw [marker_slots M hZ hF n] at hh
    exact hh hn
  · exact M.shiftMap_fixed hS (-1) 1
  · refine ⟨M.indIn 0,?_⟩
    change M.hmem (M.shiftMap (-1) (M.indIn 0)) (M.indIn 0)
    rw [M.shiftMap_ind hS]
    exact hC (-1) 0 (by decide)

end ZFNatural
end NFUTopos

end

section

/- NFUTopos/ZFCOrdinal.lean -/
namespace NFUTopos
namespace ZFOrdinal
universe u
variable {W : Type u} (m : W → W → Prop)

/-- Internal subsethood, transitivity and the von Neumann ordinal predicate.
    The latter is equivalent, in ZF with Foundation, to a transitive set
    well-ordered by membership. No external well-foundedness is asserted. -/
def Subset (a b : W) : Prop := ∀ x, m x a → m x b
def Transitive (a : W) : Prop := ∀ x y, m x a → m y x → m y a
def Ordinal (a : W) : Prop := Transitive m a ∧
  (∀ x, m x a → Transitive m x) ∧
  ∀ x y, m x a → m y a → x = y ∨ m x y ∨ m y x

def transitiveCode : ZFFormula :=
  .all 1 (.all 2 (.imp (.mem 1 0) (.imp (.mem 2 1) (.mem 2 0))))

def ordinalMembersCode : ZFFormula :=
  .all 1 (.imp (.mem 1 0)
    (.all 2 (.all 3 (.imp (.mem 2 1) (.imp (.mem 3 2) (.mem 3 1))))))

def ordinalLinearCode : ZFFormula :=
  .all 1 (.all 2 (.imp (.mem 1 0) (.imp (.mem 2 0)
    ((ZFFormula.eq 1 2).disj ((ZFFormula.mem 1 2).disj (.mem 2 1))))))

def ordinalCode : ZFFormula := transitiveCode.conj
  (ordinalMembersCode.conj ordinalLinearCode)

@[simp] theorem eval_transitiveCode (v : Nat → W) :
    transitiveCode.eval m v ↔ Transitive m (v 0) := by
  simp [transitiveCode,Transitive,update]

@[simp] theorem eval_ordinalCode (v : Nat → W) :
    ordinalCode.eval m v ↔ Ordinal m (v 0) := by
  simp [ordinalCode,ordinalMembersCode,ordinalLinearCode,Ordinal,Transitive,update]

variable {m}
open ZFNatural

theorem empty_ordinal {e : W} (he : IsEmpty m e) : Ordinal m e := by
  refine ⟨?_,?_,?_⟩
  · intro x y hx _; exact False.elim (he x hx)
  · intro x hx; exact False.elim (he x hx)
  · intro x y hx _; exact False.elim (he x hx)

theorem member_ordinal {a b : W} (hb : Ordinal m b) (hab : m a b) : Ordinal m a := by
  refine ⟨hb.2.1 a hab,?_,?_⟩
  · intro x hx; exact hb.2.1 x (hb.1 a x hab hx)
  · intro x y hx hy
    exact hb.2.2 x y (hb.1 a x hab hx) (hb.1 a y hab hy)

theorem successor_ordinal {a b : W} (ha : Ordinal m a) (hb : IsSucc m a b) :
    Ordinal m b := by
  refine ⟨?_,?_,?_⟩
  · intro x y hx hy
    apply (hb y).mpr
    rcases (hb x).mp hx with hx | rfl
    · exact Or.inl (ha.1 x y hx hy)
    · exact Or.inl hy
  · intro x hx
    rcases (hb x).mp hx with hx | rfl
    · exact ha.2.1 x hx
    · exact ha.1
  · intro x y hx hy
    rcases (hb x).mp hx with hx | rfl <;> rcases (hb y).mp hy with hy | rfl
    · exact ha.2.2 x y hx hy
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr hy)
    · exact Or.inl rfl

/-- A proper initial ordinal subset is a member. Foundation is used only
    on the internal set obtained by separating b minus a. -/
theorem proper_subset_mem (h : ZFCAxioms m) {a b : W}
    (ha : Ordinal m a) (hb : Ordinal m b) (hab : Subset m a b)
    (hne : a ≠ b) : m a b := by
  classical
  have hd : ∃ x, m x b ∧ ¬ m x a := by
    by_contra hn
    apply hne
    apply h.extensionality
    intro x
    refine ⟨hab x,?_⟩
    intro hx
    by_contra hxa
    exact hn ⟨x,hx,hxa⟩
  obtain ⟨d,hddef⟩ := h.separation ((ZFFormula.mem 0 1).neg) (fun _ => a) 0 b
  have hdmem (x : W) : m x d ↔ m x b ∧ ¬ m x a := by
    simpa [update] using hddef x
  obtain ⟨x,hx⟩ := hd
  obtain ⟨c,hcd,hmin⟩ := h.foundation d ⟨x,(hdmem x).mpr hx⟩
  have hc := (hdmem c).mp hcd
  have e : c = a := by
    apply h.extensionality
    intro z
    constructor
    · intro hz
      have hzb : m z b := hb.1 c z hc.1 hz
      by_contra hza
      exact hmin z hz ((hdmem z).mpr ⟨hzb,hza⟩)
    · intro hz
      rcases hb.2.2 z c (hab z hz) hc.1 with he | hzlt | hclt
      · exact False.elim (hc.2 (he ▸ hz))
      · exact hzlt
      · exact False.elim (hc.2 (ha.1 z c hz hclt))
  exact e ▸ hc.1

/-- Ordinal comparison in an arbitrary internal ZFC model. Intersection
    is obtained by an actual Separation instance, not external subset choice. -/
theorem compare (h : ZFCAxioms m) {a b : W}
    (ha : Ordinal m a) (hb : Ordinal m b) : a = b ∨ m a b ∨ m b a := by
  classical
  obtain ⟨c,hc⟩ := h.separation (.mem 0 1) (fun _ => b) 0 a
  have hi (x : W) : m x c ↔ m x a ∧ m x b := by
    simpa [update] using hc x
  have hca : Subset m c a := fun x hx => ((hi x).mp hx).1
  have hcb : Subset m c b := fun x hx => ((hi x).mp hx).2
  have hco : Ordinal m c := by
    refine ⟨?_,?_,?_⟩
    · intro x y hx hy
      exact (hi y).mpr ⟨ha.1 x y (hca x hx) hy,hb.1 x y (hcb x hx) hy⟩
    · intro x hx; exact ha.2.1 x (hca x hx)
    · intro x y hx hy; exact ha.2.2 x y (hca x hx) (hca y hy)
  by_cases ea : c = a
  · by_cases eb : c = b
    · exact Or.inl (ea.symm.trans eb)
    · exact Or.inr (Or.inl (ea ▸ proper_subset_mem h hco hb hcb eb))
  · by_cases eb : c = b
    · exact Or.inr (Or.inr (eb ▸ proper_subset_mem h hco ha hca ea))
    · have h1 := proper_subset_mem h hco ha hca ea
      have h2 := proper_subset_mem h hco hb hcb eb
      exact False.elim (no_self_mem h c ((hi c).mpr ⟨h1,h2⟩))

theorem numeral_ordinal (h : ZFCAxioms m) (n : Nat) : Ordinal m (numeral h n) := by
  induction n with
  | zero => exact empty_ordinal (zero_spec h)
  | succ n ih => exact successor_ordinal ih (succ_spec h _)

/-- Every member of a standard numeral is a standard smaller numeral.
    This assertion is external, by induction on the standard index. -/
theorem member_numeral (h : ZFCAxioms m) (n : Nat) {x : W}
    (hx : m x (numeral h n)) : ∃ k : Nat, k < n ∧ x = numeral h k := by
  induction n with
  | zero => exact False.elim (zero_spec h x hx)
  | succ n ih =>
    rcases (succ_spec h (numeral h n) x).mp hx with hx | hx
    · obtain ⟨k,hk,he⟩ := ih hx
      exact ⟨k,by omega,he⟩
    · exact ⟨n,by omega,hx⟩

end ZFOrdinal
end NFUTopos

end

section

/- NFUTopos/ZFCOmegaInduction.lean -/
namespace NFUTopos
namespace ZFNatural
universe u
variable {W : Type u} {m : W → W → Prop}
open ZFOrdinal

/-- The full internal induction schema for the pure first-order language.
    The induction formula can have arbitrary parameters and quantifiers.
    Its extension is formed using the frozen ZFC Separation axiom. -/
theorem formula_induction (h : ZFCAxioms m) {O : W} (hO : IsOmega m O)
    (p : ZFFormula) (v : Nat → W) (i : Nat)
    (base : p.eval m (update v i (zero h)))
    (step : ∀ x, m x O → p.eval m (update v i x) →
      p.eval m (update v i (succ h x))) :
    ∀ x, m x O → p.eval m (update v i x) := by
  obtain ⟨B,hB⟩ := h.separation p v i O
  have hind : IsInductive m B := by
    refine ⟨⟨zero h,(hB _).mpr ⟨numeral_in_inductive h hO.1 0,base⟩,zero_spec h⟩,?_⟩
    intro x hx
    obtain ⟨hxO,hxP⟩ := (hB x).mp hx
    obtain ⟨y,hy,hys⟩ := hO.1.2 x hxO
    have he := succ_unique h hys (succ_spec h x)
    refine ⟨succ h x,(hB _).mpr ⟨he ▸ hy,step x hxO hxP⟩,succ_spec h x⟩
  intro x hx
  exact ((hB x).mp (hO.2 B hind x hx)).2

/-- Every natural number of the internal model is an ordinal. -/
theorem omega_member_ordinal (h : ZFCAxioms m) {O : W} (hO : IsOmega m O) :
    ∀ x, m x O → Ordinal m x := by
  have hb : ordinalCode.eval m (update (fun _ => O) 0 (zero h)) := by
    apply (eval_ordinalCode m _).mpr
    simpa [update] using empty_ordinal (zero_spec h)
  have hs (x : W) (_ : m x O) (hx : ordinalCode.eval m (update (fun _ => O) 0 x)) :
      ordinalCode.eval m (update (fun _ => O) 0 (succ h x)) := by
    have hx' : Ordinal m x := by simpa [update] using (eval_ordinalCode m _).mp hx
    apply (eval_ordinalCode m _).mpr
    simpa [update] using successor_ordinal hx' (succ_spec h x)
  intro x hx
  have hh := formula_induction h hO ordinalCode (fun _ => O) 0 hb hs x hx
  simpa [update] using (eval_ordinalCode m _).mp hh

/-- The least inductive set is transitive. This is again an internal
    induction instance, not an induction over external natural numbers. -/
theorem omega_transitive (h : ZFCAxioms m) {O : W} (hO : IsOmega m O) :
    Transitive m O := by
  let p : ZFFormula := .all 2 (.imp (.mem 2 0) (.mem 2 1))
  have hp (x : W) : p.eval m (update (fun _ => O) 0 x) ↔ (∀ y, m y x → m y O) := by
    simp [p,update]
  have hb : p.eval m (update (fun _ => O) 0 (zero h)) := by
    apply (hp _).mpr
    intro x hx; exact False.elim (zero_spec h x hx)
  have hs (x : W) (hxO : m x O) (hx : p.eval m (update (fun _ => O) 0 x)) :
      p.eval m (update (fun _ => O) 0 (succ h x)) := by
    apply (hp _).mpr
    intro y hy
    rcases (succ_spec h x y).mp hy with hy | rfl
    · exact (hp x).mp hx y hy
    · exact hxO
  intro x y hx hy
  exact (hp x).mp (formula_induction h hO p (fun _ => O) 0 hb hs x hx) y hy

theorem omega_ordinal (h : ZFCAxioms m) {O : W} (hO : IsOmega m O) : Ordinal m O := by
  refine ⟨omega_transitive h hO,?_,?_⟩
  · intro x hx; exact (omega_member_ordinal h hO x hx).1
  · intro x y hx hy
    exact compare h (omega_member_ordinal h hO x hx) (omega_member_ordinal h hO y hy)

/-- Every internal natural is either zero or an internal successor.
    Crucially this theorem does not claim that all naturals are standard. -/
theorem omega_zero_or_succ (h : ZFCAxioms m) {O : W} (hO : IsOmega m O) :
    ∀ x, m x O → x = zero h ∨ ∃ y, m y O ∧ IsSucc m y x := by
  let p : ZFFormula := (.eq 0 2 : ZFFormula).disj
    (ZFFormula.ex 3 ((ZFFormula.mem 3 1).conj
      (.all 4 ((ZFFormula.mem 4 0).iff ((ZFFormula.mem 4 3).disj (.eq 4 3))))))
  let v : Nat → W := fun k => if k = 2 then zero h else O
  have hp (x : W) : p.eval m (update v 0 x) ↔
      x = zero h ∨ ∃ y, m y O ∧ IsSucc m y x := by
    simp [p,v,IsSucc,update]
  have hb := (hp _).mpr (Or.inl rfl)
  have hs (x : W) (hxO : m x O) (_ : p.eval m (update v 0 x)) :
      p.eval m (update v 0 (succ h x)) :=
    (hp _).mpr (Or.inr ⟨x,hxO,succ_spec h x⟩)
  intro x hx
  exact (hp x).mp (formula_induction h hO p v 0 hb hs x hx)

theorem nonstandard_above (h : ZFCAxioms m) {O k : W} (hO : IsOmega m O)
    (hk : m k O) (hns : ∀ n, k ≠ numeral h n) (n : Nat) : m (numeral h n) k := by
  rcases compare h (omega_member_ordinal h hO k hk) (numeral_ordinal h n) with he | hl | hg
  · exact False.elim (hns n he)
  · obtain ⟨i,_,he⟩ := member_numeral h n hl
    exact False.elim (hns i he)
  · exact hg

/-- Overspill for every pure first-order formula with arbitrary parameters.
    The nonstandard witness is obtained by Foundation on a genuine
    internal Separation set; no external collection is used as a set. -/
theorem formula_overspill (h : ZFCAxioms m) {O c : W} (hO : IsOmega m O)
    (hc : m c O) (hcns : ∀ n, c ≠ numeral h n)
    (p : ZFFormula) (v : Nat → W) (i : Nat)
    (hstd : ∀ n, p.eval m (update v i (numeral h n))) :
    ∃ k, m k O ∧ (∀ n, m (numeral h n) k) ∧ p.eval m (update v i k) := by
  classical
  by_contra hn
  have hbad (x : W) (hx : m x O) (hns : ∀ n, x ≠ numeral h n) :
      ¬ p.eval m (update v i x) := by
    intro hp
    exact hn ⟨x,hx,nonstandard_above h hO hx hns,hp⟩
  obtain ⟨B,hB⟩ := h.separation p.neg v i O
  have hb (x : W) : m x B ↔ m x O ∧ ¬ p.eval m (update v i x) := by
    simpa using hB x
  obtain ⟨k,hk,hmin⟩ := h.foundation B ⟨c,(hb c).mpr ⟨hc,hbad c hc hcns⟩⟩
  obtain ⟨hkO,hkp⟩ := (hb k).mp hk
  have hkns (n : Nat) : k ≠ numeral h n := by
    intro he
    exact hkp (he.symm ▸ hstd n)
  rcases omega_zero_or_succ h hO k hkO with hz | ⟨l,hl,hls⟩
  · exact hkns 0 hz
  · have hlns (n : Nat) : l ≠ numeral h n := by
      intro he
      have hspec : IsSucc m (numeral h n) k := he ▸ hls
      exact hkns (n+1) (succ_unique h hspec (succ_spec h _))
    have hlk : m l k := (hls l).mpr (Or.inr rfl)
    exact hmin l hlk ((hb l).mpr ⟨hl,hbad l hl hlns⟩)

end ZFNatural
end NFUTopos

end

section

/- NFUTopos/ZFCOrdinalShift.lean -/
namespace NFUTopos
namespace ZFOrdinal
universe u
variable {W : Type u} {m : W → W → Prop}
open ZFNatural

/-- External standard finite iteration of the internal ordinal successor.
    This is not an internal transfinite recursion. -/
noncomputable def advance (h : ZFCAxioms m) : Nat → W → W
  | 0, x => x
  | n+1, x => advance h n (succ h x)

@[simp] theorem advance_zero (h : ZFCAxioms m) (x : W) : advance h 0 x = x := rfl
@[simp] theorem advance_succ (h : ZFCAxioms m) (n : Nat) (x : W) :
    advance h (n+1) x = advance h n (succ h x) := rfl

theorem advance_add (h : ZFCAxioms m) (n k : Nat) (x : W) :
    advance h (n+k) x = advance h k (advance h n x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [show n+1+k = (n+k)+1 by omega]
    simp only [advance_succ,ih]

theorem advance_ordinal (h : ZFCAxioms m) (n : Nat) {x : W} (hx : Ordinal m x) :
    Ordinal m (advance h n x) := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih => exact ih (successor_ordinal hx (succ_spec h x))

theorem advance_mem (h : ZFCAxioms m) {x : W} (i j : Nat) (hij : i < j) :
    m (advance h i x) (advance h j x) := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    have he : advance h (j+1) x = succ h (advance h j x) := by
      rw [advance_add]; rfl
    rw [he]
    apply (succ_spec h _ _).mpr
    by_cases e : i = j
    · exact Or.inr (congrArg (fun n => advance h n x) e)
    · exact Or.inl (ih i (by omega))

/-- A distinct pure membership formula for each STANDARD finite gap.
    Free names 0 and 1 are the lower and upper ordinal. Bound variables
    are kept apart by the capture-free two-slot instantiation operation. -/
def gapCode : Nat → ZFFormula
  | 0 => .mem 0 1
  | n+1 => ZFFormula.ex 2
      ((ZFFormula.all 3 ((ZFFormula.mem 3 2).iff
        ((ZFFormula.mem 3 0).disj (.eq 3 0)))).conj
        (ZFCode.inst2 (gapCode n) 0 1 2 1))

theorem eval_gapCode (h : ZFCAxioms m) (n : Nat) (v : Nat → W) :
    (gapCode n).eval m v ↔ m (advance h n (v 0)) (v 1) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    have hh : (gapCode (n+1)).eval m v ↔ ∃ x, IsSucc m (v 0) x ∧
        m (advance h n x) (v 1) := by
      simp [gapCode,ih,update,IsSucc]
    rw [hh,advance_succ]
    constructor
    · rintro ⟨x,hx,hm⟩
      have he := succ_unique h hx (succ_spec h _)
      exact he ▸ hm
    · intro hm
      exact ⟨succ h (v 0),succ_spec h _,hm⟩

inductive OrdinalTest where
  | ordinal
  | aboveOmega

def ordinalTestCode : OrdinalTest → ZFFormula
  | .ordinal => ordinalCode
  | .aboveOmega => .mem 2 0

abbrev OrdinalReq := EMRequirement MarkerTest OrdinalTest Nat

/-- Retain exactly the fixed-marker requirements; add the omega requirement
    explicitly when applying the previously proved finite seed lemma. -/
def fixedOnly : List OrdinalReq → List MarkerReq
  | [] => []
  | .fixed t :: rs => .fixed t :: fixedOnly rs
  | _ :: rs => fixedOnly rs

theorem fixedOnly_mem (rs : List OrdinalReq) (t : MarkerTest)
    (ht : EMRequirement.fixed t ∈ rs) : EMRequirement.fixed t ∈ fixedOnly rs := by
  induction rs with
  | nil => simp at ht
  | cons r rs ih =>
    simp only [List.mem_cons] at ht
    rcases ht with e | ht
    · subst r; simp [fixedOnly]
    · have hh := ih ht
      cases r <;> simp_all [fixedOnly]

/-- Largest STANDARD gap mentioned in a finite constraint list. -/
def maxGap : List OrdinalReq → Nat
  | [] => 0
  | .binary n _ _ _ :: rs => max n (maxGap rs)
  | _ :: rs => maxGap rs

theorem maxGap_bound (rs : List OrdinalReq) (n : Nat) (i j : Int) (hij : i < j)
    (hn : EMRequirement.binary n i j hij ∈ rs) : n ≤ maxGap rs := by
  induction rs with
  | nil => simp at hn
  | cons r rs ih =>
    simp only [List.mem_cons] at hn
    rcases hn with e | hn
    · subst r; simp [maxGap]
    · have hh := ih hn
      cases r with
      | shift q => exact hh
      | fixed t => exact hh
      | unary a k => exact hh
      | binary b k l hkl => exact le_trans hh (le_max_right _ _)

/-- Full finite realization for the infinite-ordinal/standard-gap variant.
    The seed is a sparse sequence of finite successor iterates of omega.
    This does not claim the seed consists of limit ordinals. -/
theorem ordinal_seed_exists {W : Type} {m : W → W → Prop} (h : ZFCAxioms m)
    (rs : List OrdinalReq) : ∃ (fixed : Nat → W) (seed : Nat → W),
      (∀ c, EMRequirement.fixed c ∈ rs → (markerCode c).eval m fixed) ∧
      (∀ a i, EMRequirement.unary a i ∈ rs → ∀ n,
        (ordinalTestCode a).eval m (fun k => if k = 0 then seed n else fixed k)) ∧
      (∀ b i j (hh : i < j), EMRequirement.binary b i j hh ∈ rs → ∀ n l, n < l →
        (gapCode b).eval m (fun k => if k = 0 then seed n else if k = 1 then seed l else fixed k)) := by
  let rs' : List MarkerReq := .fixed .omega :: fixedOnly rs
  obtain ⟨v,_,hv,_,_⟩ := marker_seed_exists h rs'
  let O := v 2
  have hO : IsOmega m O := by
    have hh := hv .omega (by simp [rs'])
    simpa [markerCode,O,update] using hh
  let K := maxGap rs + 1
  let seed (n : Nat) := advance h (K*n+1) O
  refine ⟨v,seed,?_,?_,?_⟩
  · intro c hc
    exact hv c (by simp [rs',fixedOnly_mem rs c hc])
  · intro a i _ n
    cases a with
    | ordinal =>
      simpa [ordinalTestCode,seed] using advance_ordinal h (K*n+1) (omega_ordinal h hO)
    | aboveOmega =>
      simpa [ordinalTestCode,seed,O] using advance_mem h (x := O) 0 (K*n+1) (by omega)
  · intro b i j hij hb n l hnl
    have hbK : b < K := by
      have hh := maxGap_bound rs b i j hij hb
      dsimp [K]; omega
    have hmul : K*(n+1) ≤ K*l := Nat.mul_le_mul_left K (by omega)
    have hi : K*n+1+b < K*l+1 := by
      rw [Nat.mul_succ] at hmul
      omega
    apply (eval_gapCode h b _).mpr
    simp only [if_true,show (0 : Nat) ≠ 1 by decide,if_false,seed,← advance_add]
    exact advance_mem h _ _ hi

/-- A stronger source-model theorem than the finite-ordinal automorphism:
    all indiscernibles are infinite ordinals and the ordered pair constraints
    give EVERY standard finite successor gap. -/
theorem exists_ordinal_shift_hull (h : HasZFCModel) :
    ∃ V : Type, ∃ (M : EMData V), ZFCAxioms M.hmem ∧ M.ShiftInvariant ∧
      (∀ t, (EMRequirement.fixedTest (markerCode t)).Holds M) ∧
      (∀ i, Ordinal M.hmem (M.indIn i) ∧ M.hmem (M.fixedIn 2) (M.indIn i)) ∧
      (∀ n i j, i < j → (EMRequirement.binaryTest (gapCode n) i j).Holds M) := by
  classical
  obtain ⟨W,m,hm⟩ := h
  let z := Classical.choice hm.nonempty
  obtain ⟨V,M,hM,hs,hfixed,hunary,hgap⟩ :=
    EMRequirement.combined_compactness m hm z markerCode ordinalTestCode gapCode (ordinal_seed_exists hm)
  refine ⟨V,M,M.hull_zfc hM,hs,hfixed,?_,hgap⟩
  intro i
  have h1 := hunary .ordinal i
  have h2 := hunary .aboveOmega i
  have lift (p : ZFFormula) (hp : (EMRequirement.unaryTest p i).Holds M) :
      p.eval M.hmem (fun k => if k = 0 then M.indIn i else M.fixedIn k) := by
    apply (M.elementary _ _).mpr
    have he : (fun k => (if k = 0 then M.indIn i else M.fixedIn k).val) =
        (fun k => M.value ((EMRequirement.unaryTest p i).args k)) := by
      funext k
      by_cases hk : k = 0 <;> simp [hk,EMRequirement.unaryTest,EMData.indIn,EMData.fixedIn,EMData.termIn]
    rw [he]
    exact hp
  exact ⟨by simpa [ordinalTestCode] using lift _ h1,
    by simpa [ordinalTestCode] using lift _ h2⟩

/-- Move a standard gap test to the elementary hull. -/
theorem hull_gap {W : Type} (M : EMData W) (hZ : ZFCAxioms M.hmem)
    (n : Nat) (i j : Int)
    (hp : (EMRequirement.binaryTest (gapCode n) i j).Holds M) :
    M.hmem (advance hZ n (M.indIn i)) (M.indIn j) := by
  let v : Nat → M.Hull := fun k => if k = 0 then M.indIn i else if k = 1 then M.indIn j else M.fixedIn k
  have hh : (gapCode n).eval M.hmem v := by
    apply (M.elementary _ _).mpr
    have he : (fun k => (v k).val) =
        (fun k => M.value ((EMRequirement.binaryTest (gapCode n) i j).args k)) := by
      funext k
      by_cases h0 : k = 0 <;> by_cases h1 : k = 1 <;>
        simp_all [v,EMRequirement.binaryTest,EMData.indIn,EMData.fixedIn,EMData.termIn]
    rw [he]
    exact hp
  simpa [v] using (eval_gapCode hZ n v).mp hh

/-- Exact new intermediate endpoint. Unlike the required final model, alpha
    need not be a LIMIT ordinal; the gap here is external-standard finite.
    In particular this does not assert delta + omega*2 < alpha. -/
theorem exists_infinite_ordinal_shift (h : HasZFCModel) :
    ∃ W : Type, ∃ m : W → W → Prop, ∃ hZ : ZFCAxioms m,
      ∃ j : EMData.MemAutomorphism W m, ∃ O c alpha : W,
      IsOmega m O ∧ m c O ∧ (∀ n, c ≠ numeral hZ n) ∧ j.toFun c = c ∧
      Ordinal m alpha ∧ Ordinal m (j.toFun alpha) ∧ m O (j.toFun alpha) ∧
      (∀ n : Nat, m (advance hZ n (j.toFun alpha)) alpha) := by
  obtain ⟨V,M,hZ,hS,hF,hOrd,hgap⟩ := exists_ordinal_shift_hull h
  let j := M.automorphism hS (-1)
  have hj : j.toFun (M.indIn 0) = M.indIn (-1) := by
    change M.shiftMap (-1) (M.indIn 0) = M.indIn (-1)
    simpa using M.shiftMap_ind hS (-1) 0
  refine ⟨M.Hull,M.hmem,hZ,j,M.fixedIn 2,M.fixedIn 1,M.indIn 0,?_,?_,?_,?_,(hOrd 0).1,?_,?_,?_⟩
  · simpa [markerCode,update] using marker_hull_eval M hF .omega
  · exact marker_hull_eval M hF .member
  · intro n hn
    have hh := marker_hull_eval M hF (.avoid n)
    change M.fixedIn 1 ≠ M.fixedIn (n+3) at hh
    rw [marker_slots M hZ hF n] at hh
    exact hh hn
  · exact M.shiftMap_fixed hS (-1) 1
  · rw [hj]; exact (hOrd (-1)).1
  · rw [hj]; exact (hOrd (-1)).2
  · intro n
    rw [hj]
    exact hull_gap M hZ n (-1) 0 (hgap n (-1) 0 (by decide))

end ZFOrdinal
end NFUTopos

end

section

/- NFUTopos/ZFCDefinableCut.lean -/
namespace NFUTopos
namespace ZFDefinableCut
universe u
variable {W : Type u} {m : W → W → Prop}
open ZFNatural

/-- The external carrier of an actual internal source-model set. -/
abbrev Carrier (m : W → W → Prop) (a : W) := {x : W // m x a}

/-- Internal subsets must be represented by a source-model set with EXACTLY
    the displayed members, not merely the same trace on the carrier. -/
def Internal (m : W → W → Prop) (a : W) (X : Carrier m a → Prop) : Prop :=
  ∃ b : W, ∀ x : W, m x b ↔ ∃ z : Carrier m a, z.val = x ∧ X z

/-- A stage predicate is a pure membership formula with parameters v,
    evaluated at an internal natural i and a source-model element x. -/
def Stage (p : ZFFormula) (v : Nat → W) (i x : W) : Prop :=
  p.eval m (update (update v 0 i) 1 x)

/-- A formula expressing that the internal set at name 3 has a member
    outside the stage at name 0. The stage formula is capture-free. -/
def badCode (p : ZFFormula) : ZFFormula :=
  ZFFormula.ex 2 ((ZFFormula.mem 2 3).conj
    (ZFCode.inst2 p 0 1 0 2).neg)

theorem eval_badCode (p : ZFFormula) (v : Nat → W) (b i : W) :
    (badCode p).eval m (update (update (ZFCode.extend v) 3 b) 0 i) ↔
      ∃ x, m x b ∧ ¬ Stage (m := m) p v i x := by
  let w := update (update (ZFCode.extend v) 3 b) 0 i
  have hw (x : W) : ZFCode.params (update w 2 x) = v := by
    simp [w]
  have ha (x : W) : (update w 2 x) 0 = i := by simp [w,update]
  have hb (x : W) : (update w 2 x) 3 = b := by simp [w,update]
  change (badCode p).eval m w ↔ _
  rw [badCode,ZFFormula.eval_ex]
  apply exists_congr
  intro x
  have hi := ZFCode.eval_inst2 m (update w 2 x) p 0 1 0 2
    (by decide) (by decide) (by decide)
  simp only [ZFFormula.eval_conj,ZFCode.eval_mem,ZFFormula.eval_neg,
    ZFCode.update_at,hi,hw,ha,hb,Stage]

/-- This is the actual overspill instance needed for any definable rank
    stage sequence, obtained using the pure first-order induction theorem.
    The carrier, stage formula and parameters all belong to one model. -/
theorem stage_overspill (h : ZFCAxioms m) {O c a : W}
    (hO : IsOmega m O) (hc : m c O) (hcns : ∀ n, c ≠ numeral h n)
    (p : ZFFormula) (v : Nat → W) (X : Carrier m a → Prop)
    (hX : Internal m a X)
    (hstd : ∀ n, ∃ x, X x ∧ ¬ Stage (m := m) p v (numeral h n) x.val) :
    ∃ k, m k O ∧ (∀ n, m (numeral h n) k) ∧
      ∃ x, X x ∧ ¬ Stage (m := m) p v k x.val := by
  obtain ⟨b,hb⟩ := hX
  let w := update (ZFCode.extend v) 3 b
  have hP (i : W) : (badCode p).eval m (update w 0 i) ↔
      ∃ x : Carrier m a, X x ∧ ¬ Stage (m := m) p v i x.val := by
    rw [show (badCode p).eval m (update w 0 i) ↔
      ∃ x : W, m x b ∧ ¬ Stage (m := m) p v i x from eval_badCode p v b i]
    constructor
    · rintro ⟨x,hxb,hnot⟩
      obtain ⟨z,hz,hzX⟩ := (hb x).mp hxb
      exact ⟨z,hzX,hz.symm ▸ hnot⟩
    · rintro ⟨z,hz,hnot⟩
      exact ⟨z.val,(hb z.val).mpr ⟨z,rfl,hz⟩,hnot⟩
  obtain ⟨k,hk,hlarge,hbad⟩ := formula_overspill h hO hc hcns
    (badCode p) w 0 (fun n => (hP _).mpr (hstd n))
  exact ⟨k,hk,hlarge,(hP k).mp hbad⟩

/-- Build the frozen RankCut interface with genuine overspill, from an
    internal carrier and a definable monotone family of stages. No extra
    least-number or overspill hypothesis is accepted. The existence of
    the particular stage family used by the target model is a separate
    outstanding construction. -/
noncomputable def toRankCut (h : ZFCAxioms m) {O c a : W}
    (hO : IsOmega m O) (hc : m c O) (hcns : ∀ n, c ≠ numeral h n)
    (p : ZFFormula) (v : Nat → W)
    (hmono : ∀ i j, m i O → m j O → (i = j ∨ m i j) → ∀ x,
      Stage (m := m) p v i x → Stage (m := m) p v j x) :
    RankCut (Carrier m a) (Carrier m O) where
  internal := Internal m a
  std n := ⟨numeral h n,numeral_in_inductive h hO.1 n⟩
  le i j := i.val = j.val ∨ m i.val j.val
  stage i x := Stage (m := m) p v i.val x.val
  mono i j hij x hx := hmono i.val j.val i.property j.property hij x.val hx
  overspill X hX hstd := by
    obtain ⟨k,hk,hlarge,x,hx,hnot⟩ := stage_overspill h hO hc hcns p v X hX hstd
    exact ⟨⟨k,hk⟩,fun n => Or.inr (hlarge n),x,hx,hnot⟩

end ZFDefinableCut
end NFUTopos

end

section

/- NFUTopos/ZFCFiniteRecursion.lean -/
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

end

section

/- NFUTopos/ZFCLimitOrdinal.lean -/
namespace NFUTopos
namespace ZFOrdinal
universe u
variable {W : Type u} {m : W → W → Prop}
open ZFNatural ZFFiniteRecursion ZFFormula

/-- Nonzero ordinal with no largest member. In ZFC this is precisely the
    nonzero limit-ordinal predicate, also in nonstandard models. -/
def LimitOrdinal (m : W → W → Prop) (a : W) : Prop :=
  Ordinal m a ∧ (∃ x, m x a) ∧ ∀ x, m x a → ∃ y, m y a ∧ m x y

def ordinalAtCode (i : Nat) : ZFFormula :=
  let k := i+1
  let l := i+2
  let q := i+3
  (ZFFormula.all k (.all l (.imp (.mem k i) (.imp (.mem l k) (.mem l i))))).conj
    ((ZFFormula.all k (.imp (.mem k i) (.all l (.all q (.imp (.mem l k)
      (.imp (.mem q l) (.mem q k))))))).conj
      (ZFFormula.all k (.all l (.imp (.mem k i) (.imp (.mem l i)
        ((.eq k l : ZFFormula).disj ((.mem k l : ZFFormula).disj (.mem l k))))))))

@[simp] theorem eval_ordinalAtCode (v : Nat → W) (i : Nat) :
    (ordinalAtCode i).eval m v ↔ Ordinal m (v i) := by
  have h1 : i ≠ i+1 := by omega
  have h2 : i ≠ i+2 := by omega
  have h3 : i ≠ i+3 := by omega
  have h4 : i+1 ≠ i+2 := by omega
  have h5 : i+1 ≠ i+3 := by omega
  have h6 : i+2 ≠ i+3 := by omega
  simp [ordinalAtCode,Ordinal,Transitive,update,h1,h2,h3,h4,h5,h6]

def ordinalInvariant : Invariant m where
  prop := Ordinal m
  code := ordinalAtCode
  correct := eval_ordinalAtCode

theorem successor_iterates_ordinal (h : ZFCAxioms m) {O a : W} (hO : IsOmega m O)
    (ha : Ordinal m a) (n : W) (hn : m n O) (x : W)
    (hx : Value (successorStep h) (zero h) a n x) : Ordinal m x :=
  value_invariant h (successorStep h) ordinalInvariant hO a ha
    (fun _ _ h1 h2 => successor_ordinal h1 h2) n hn x hx

def limitCode : ZFFormula := ordinalCode.conj
  ((ZFFormula.ex 1 (.mem 1 0)).conj (.all 1 (.imp (.mem 1 0)
    (.ex 2 ((.mem 2 0 : ZFFormula).conj (.mem 1 2))))))

@[simp] theorem eval_limitCode (v : Nat → W) :
    limitCode.eval m v ↔ LimitOrdinal m (v 0) := by
  simp [limitCode,LimitOrdinal,update]

/-- Every ordinal is strictly below an actual limit ordinal of the source
    model. The witness is the union of the internal range of successor
    iteration along omega, so this is not an external omega-union. -/
theorem limit_above (h : ZFCAxioms m) {O a : W} (hO : IsOmega m O) (ha : Ordinal m a) :
    ∃ b, LimitOrdinal m b ∧ m a b := by
  obtain ⟨r,hr⟩ := range_exists h (successorStep h) hO a
  obtain ⟨b,hb⟩ := h.union r
  have hord (x : W) (hx : m x r) : Ordinal m x := by
    obtain ⟨n,hn,hv⟩ := (hr x).mp hx
    exact successor_iterates_ordinal h hO ha n hn x hv
  have hclosed (x : W) (hx : m x r) : m (succ h x) r := by
    obtain ⟨n,hn,hv⟩ := (hr x).mp hx
    obtain ⟨k,hk,hks⟩ := hO.1.2 n hn
    have hsn : m (succ h n) O := (succ_unique h hks (succ_spec h n)) ▸ hk
    exact (hr _).mpr ⟨succ h n,hsn,value_next h (successorStep h) hO hn hv (succ_spec h x)⟩
  have hrb (x : W) (hx : m x r) : m x b :=
    (hb x).mpr ⟨succ h x,hclosed x hx,(succ_spec h x x).mpr (Or.inr rfl)⟩
  have horb (x : W) (hx : m x b) : Ordinal m x := by
    obtain ⟨y,hy,hxy⟩ := (hb x).mp hx
    exact member_ordinal (hord y hy) hxy
  have hab : m a b := hrb a ((hr a).mpr
    ⟨zero h,numeral_in_inductive h hO.1 0,value_zero h (successorStep h) a⟩)
  refine ⟨b,⟨?_,⟨a,hab⟩,?_⟩,hab⟩
  · refine ⟨?_,fun x hx => (horb x hx).1,?_⟩
    · intro x y hx hy
      obtain ⟨z,hz,hxz⟩ := (hb x).mp hx
      exact (hb y).mpr ⟨z,hz,(hord z hz).1 x y hxz hy⟩
    · intro x y hx hy
      exact compare h (horb x hx) (horb y hy)
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := (hb x).mp hx
    exact ⟨y,hrb y hy,hxy⟩

/-- In a limit ordinal, every successor of a member is still a member. -/
theorem limit_succ_mem (h : ZFCAxioms m) {b x : W} (hb : LimitOrdinal m b) (hx : m x b) :
    m (succ h x) b := by
  obtain ⟨y,hy,hxy⟩ := hb.2.2 x hx
  rcases successor_atMost h (member_ordinal hb.1 hy) hxy (succ_spec h x) with hlt | he
  · exact hb.1.1 y _ hy hlt
  · exact he.symm ▸ hy

/-- Every standard finite successor of a member stays below the same limit.
    The limit predicate, rather than this external iteration alone, is what
    also provides closure under internal finite iteration. -/
theorem limit_advance_mem (h : ZFCAxioms m) {b x : W} (hb : LimitOrdinal m b)
    (hx : m x b) : ∀ n : Nat, m (advance h n x) b := by
  intro n
  induction n generalizing x with
  | zero => exact hx
  | succ n ih => exact ih (limit_succ_mem h hb hx)


/-- The least limit ordinal strictly above a. For an ordinal a, this is
    the ordinary ordinal a + omega. We use the order characterization,
    avoiding any unformalized ordinal-addition operator. -/
def NextLimit (m : W → W → Prop) (a b : W) : Prop :=
  LimitOrdinal m b ∧ m a b ∧ ∀ c, LimitOrdinal m c → m a c → b = c ∨ m b c

theorem next_limit_exists (h : ZFCAxioms m) {O a : W} (hO : IsOmega m O) (ha : Ordinal m a) :
    ∃ b, NextLimit m a b := by
  obtain ⟨B,hB,haB⟩ := limit_above h hO ha
  let p := limitCode.conj (.mem 5 0)
  obtain ⟨r,hr⟩ := h.separation p (fun _ => a) 0 (succ h B)
  have hr' (x : W) : m x r ↔ AtMost m x B ∧ LimitOrdinal m x ∧ m a x := by
    simpa [p,AtMost,update,succ_spec h B x] using hr x
  have hBr : m B r := (hr' B).mpr ⟨Or.inr rfl,hB,haB⟩
  obtain ⟨b,hbr,hmin⟩ := h.foundation r ⟨B,hBr⟩
  obtain ⟨hbB,hb,hab⟩ := (hr' b).mp hbr
  refine ⟨b,hb,hab,?_⟩
  intro c hc hac
  rcases compare h hb.1 hc.1 with he | hlt | hgt
  · exact Or.inl he
  · exact Or.inr hlt
  · have hcB : AtMost m c B := by
      rcases hbB with hbB | he
      · exact Or.inl (hB.1.1 b c hbB hgt)
      · exact Or.inl (he ▸ hgt)
    exact False.elim (hmin c hgt ((hr' c).mpr ⟨hcB,hc,hac⟩))

theorem next_limit_unique {a b c : W} (h : ZFCAxioms m)
    (hb : NextLimit m a b) (hc : NextLimit m a c) : b = c := by
  rcases hb.2.2 c hc.1 hc.2.1 with he | hbc
  · exact he
  · rcases hc.2.2 b hb.1 hb.2.1 with he | hcb
    · exact he.symm
    · exact False.elim (no_self_mem h c (hc.1.1.1 b c hbc hcb))

/-- A sequence of actual internal limit ordinals, constructed externally
    only as a seed for finite satisfiability. Each value is an element of
    the same model of ZFC. -/
noncomputable def limitSeed (h : ZFCAxioms m) {O : W} (hO : IsOmega m O) :
    Nat → {x : W // LimitOrdinal m x ∧ m O x}
  | 0 => ⟨Classical.choose (limit_above h hO (omega_ordinal h hO)),
      Classical.choose_spec (limit_above h hO (omega_ordinal h hO))⟩
  | n+1 =>
    let a := limitSeed h hO n
    let hex := limit_above h hO a.property.1.1
    let b := Classical.choose hex
    let hb := Classical.choose_spec hex
    ⟨b,hb.1,hb.1.1.1 a.val O hb.2 a.property.2⟩

theorem limitSeed_mem (h : ZFCAxioms m) {O : W} (hO : IsOmega m O) (i j : Nat) (hij : i < j) :
    m (limitSeed h hO i).val (limitSeed h hO j).val := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    have hstep : m (limitSeed h hO j).val (limitSeed h hO (j+1)).val :=
      (Classical.choose_spec (limit_above h hO (limitSeed h hO j).property.1.1)).2
    by_cases he : i = j
    · exact he.symm ▸ hstep
    · exact (limitSeed h hO (j+1)).property.1.1.1 _ _ hstep (ih i (by omega))

inductive LimitTest where
  | isLimit
  | aboveOmega

def limitTestCode : LimitTest → ZFFormula
  | .isLimit => limitCode
  | .aboveOmega => .mem 2 0

abbrev LimitReq := EMRequirement MarkerTest LimitTest Unit

def limitFixedOnly : List LimitReq → List MarkerReq
  | [] => []
  | .fixed t :: rs => .fixed t :: limitFixedOnly rs
  | _ :: rs => limitFixedOnly rs

theorem limitFixedOnly_mem (rs : List LimitReq) (t : MarkerTest)
    (ht : EMRequirement.fixed t ∈ rs) : EMRequirement.fixed t ∈ limitFixedOnly rs := by
  induction rs with
  | nil => simp at ht
  | cons r rs ih =>
    simp only [List.mem_cons] at ht
    rcases ht with e | ht
    · subst r; simp [limitFixedOnly]
    · have hh := ih ht
      cases r <;> simp_all [limitFixedOnly]

/-- Finite seed for genuine limit ordinals plus the nonstandard marker. -/
theorem limit_seed_exists {W : Type} {m : W → W → Prop} (h : ZFCAxioms m) (rs : List LimitReq) :
    ∃ (fixed : Nat → W) (seed : Nat → W),
      (∀ c, EMRequirement.fixed c ∈ rs → (markerCode c).eval m fixed) ∧
      (∀ a i, EMRequirement.unary a i ∈ rs → ∀ n,
        (limitTestCode a).eval m (fun k => if k = 0 then seed n else fixed k)) ∧
      (∀ b i j (hh : i < j), EMRequirement.binary b i j hh ∈ rs → ∀ n l, n < l →
        (chainCode b).eval m (fun k => if k = 0 then seed n else if k = 1 then seed l else fixed k)) := by
  let rs' : List MarkerReq := .fixed .omega :: limitFixedOnly rs
  obtain ⟨v,_,hv,_,_⟩ := marker_seed_exists h rs'
  let O := v 2
  have hO : IsOmega m O := by
    have hh := hv .omega (by simp [rs'])
    simpa [markerCode,O,update] using hh
  let s := limitSeed h hO
  refine ⟨v,fun n => (s n).val,?_,?_,?_⟩
  · intro c hc
    exact hv c (by simp [rs',limitFixedOnly_mem rs c hc])
  · intro t i _ n
    cases t with
    | isLimit => simpa [limitTestCode] using (s n).property.1
    | aboveOmega => simpa [limitTestCode,O] using (s n).property.2
  · intro b i j hij _ n l hnl
    simpa [chainCode,s] using limitSeed_mem h hO n l hnl

/-- Nonstandard model of ZFC with an integer-indexed chain of genuine
    infinite limit ordinals and its term-hull shift. -/
theorem exists_limit_shift_hull (h : HasZFCModel) :
    ∃ V : Type, ∃ M : EMData V, ZFCAxioms M.hmem ∧ M.ShiftInvariant ∧
      (∀ t, (EMRequirement.fixedTest (markerCode t)).Holds M) ∧
      (∀ i, LimitOrdinal M.hmem (M.indIn i) ∧ M.hmem (M.fixedIn 2) (M.indIn i)) ∧
      (∀ i j, i < j → M.hmem (M.indIn i) (M.indIn j)) := by
  classical
  obtain ⟨W,m,hm⟩ := h
  let z := Classical.choice hm.nonempty
  obtain ⟨V,M,hM,hs,hfixed,hunary,hchain⟩ :=
    EMRequirement.combined_compactness m hm z markerCode limitTestCode chainCode (limit_seed_exists hm)
  refine ⟨V,M,M.hull_zfc hM,hs,hfixed,?_,?_⟩
  · intro i
    have lift (p : ZFFormula) (hp : (EMRequirement.unaryTest p i).Holds M) :
        p.eval M.hmem (fun k => if k = 0 then M.indIn i else M.fixedIn k) := by
      apply (M.elementary _ _).mpr
      have he : (fun k => (if k = 0 then M.indIn i else M.fixedIn k).val) =
          (fun k => M.value ((EMRequirement.unaryTest p i).args k)) := by
        funext k
        by_cases hk : k = 0 <;> simp [hk,EMRequirement.unaryTest,EMData.indIn,EMData.fixedIn,EMData.termIn]
      rw [he]
      exact hp
    exact ⟨by simpa [limitTestCode] using lift _ (hunary .isLimit i),
      by simpa [limitTestCode] using lift _ (hunary .aboveOmega i)⟩
  · intro i j hij
    have hh := hchain () i j hij
    simpa [EMRequirement.binaryTest,EMConstraint.Holds,chainCode,EMData.hmem,EMData.indIn,EMData.termIn] using hh

/-- If the original ordinal is below a limit then its next limit is at
    most that bound, and is strictly below any larger ordinal. -/
theorem next_limit_below {a b c d : W} (hb : NextLimit m a b) (hc : LimitOrdinal m c)
    (hd : Ordinal m d) (hac : m a c) (hcd : m c d) : m b d := by
  rcases hb.2.2 c hc hac with e | hbc
  · exact e.symm ▸ hcd
  · exact hd.1 c b hcd hbc

/-- Full spacing in the order-theoretic form used by the rank construction:
    delta = j(alpha), beta is its next limit, gamma the next limit of beta,
    and gamma < alpha. These correspond to delta+omega and delta+omega*2.
    No ordinal addition or rank hierarchy is silently assumed here. -/
theorem exists_spaced_limit_shift (h : HasZFCModel) :
    ∃ W : Type, ∃ m : W → W → Prop, ∃ hZ : ZFCAxioms m,
      ∃ j : EMData.MemAutomorphism W m, ∃ O c alpha beta gamma : W,
      IsOmega m O ∧ m c O ∧ (∀ n, c ≠ numeral hZ n) ∧ j.toFun c = c ∧
      LimitOrdinal m alpha ∧ LimitOrdinal m (j.toFun alpha) ∧ m O (j.toFun alpha) ∧
      NextLimit m (j.toFun alpha) beta ∧ NextLimit m beta gamma ∧ m gamma alpha := by
  obtain ⟨V,M,hZ,hS,hF,hLim,hchain⟩ := exists_limit_shift_hull h
  let j := M.automorphism hS (-3)
  let alpha := M.indIn 0
  let delta := M.indIn (-3)
  have hj : j.toFun alpha = delta := by
    change M.shiftMap (-3) (M.indIn 0) = M.indIn (-3)
    simpa using M.shiftMap_ind hS (-3) 0
  have hO : IsOmega M.hmem (M.fixedIn 2) := by
    simpa [markerCode,update] using marker_hull_eval M hF .omega
  obtain ⟨beta,hbeta⟩ := next_limit_exists hZ hO (hLim (-3)).1.1
  obtain ⟨gamma,hgamma⟩ := next_limit_exists hZ hO hbeta.1.1
  have hbmid : M.hmem beta (M.indIn (-1)) := next_limit_below hbeta
    (hLim (-2)).1 (hLim (-1)).1.1 (hchain (-3) (-2) (by decide)) (hchain (-2) (-1) (by decide))
  have hga : M.hmem gamma alpha := next_limit_below hgamma
    (hLim (-1)).1 (hLim 0).1.1 hbmid (hchain (-1) 0 (by decide))
  refine ⟨M.Hull,M.hmem,hZ,j,M.fixedIn 2,M.fixedIn 1,alpha,beta,gamma,hO,?_,?_,?_,(hLim 0).1,?_,?_,?_,hgamma,hga⟩
  · exact marker_hull_eval M hF .member
  · intro n hn
    have hh := marker_hull_eval M hF (.avoid n)
    change M.fixedIn 1 ≠ M.fixedIn (n+3) at hh
    rw [marker_slots M hZ hF n] at hh
    exact hh hn
  · exact M.shiftMap_fixed hS (-3) 1
  · rw [hj]; exact (hLim (-3)).1
  · rw [hj]; exact (hLim (-3)).2
  · rw [hj]; exact hbeta

end ZFOrdinal
end NFUTopos

end

section

/- NFUTopos/ZFCPowerStages.lean -/
namespace NFUTopos
namespace ZFPowerStages
universe u
variable {W : Type u} {m : W → W → Prop}
open ZFNatural ZFOrdinal ZFFiniteRecursion ZFFormula

/-- Monotonicity of the actual internal finite powerset computation.
    First prove transitivity of every edge value of a fixed run, using
    internal induction on the index, not external recursion. -/
def edgeTransCode : ZFFormula := .all 3 (.imp (edgeCode 1 0 3) (transitiveAtCode 3))

@[simp] theorem eval_edgeTransCode (v : Nat → W) :
    edgeTransCode.eval m v ↔ ∀ x, Edge m (v 1) (v 0) x → Transitive m x := by
  simp [edgeTransCode,update]

theorem run_transitive (h : ZFCAxioms m) {O a n g : W} (hO : IsOmega m O)
    (ha : Transitive m a) (hn : m n O) (hg : Run (powersetStep h) (zero h) a n g) :
    ∀ i, m i O → ∀ x, Edge m g i x → Transitive m x := by
  let v : Nat → W := fun _ => g
  have hv (i : W) : edgeTransCode.eval m (update v 0 i) ↔
      ∀ x, Edge m g i x → Transitive m x := by simp [v,update]
  have hb : edgeTransCode.eval m (update v 0 (zero h)) := by
    apply (hv _).mpr
    intro x hx
    obtain ⟨y,_,hu⟩ := hg.2.1 (zero h) (hg.2.2.1 _ _ hg.1)
    have e := (hu x hx).trans (hu a hg.1).symm
    exact e.symm ▸ ha
  have hs (i : W) (_ : m i O) (ih : edgeTransCode.eval m (update v 0 i)) :
      edgeTransCode.eval m (update v 0 (succ h i)) := by
    apply (hv _).mpr
    intro x hx
    have hi := predecessor_below h (omega_member_ordinal h hO n hn) (hg.2.2.1 _ _ hx)
    obtain ⟨y,hy,_⟩ := hg.2.1 i (Or.inl hi)
    exact transitive_power ((hv i).mp ih y hy) (hg.2.2.2 i (succ h i) y x hi (succ_spec h i) hy hx)
  intro i hi
  exact (hv i).mp (formula_induction h hO edgeTransCode v 0 hb hs i hi)

def subsetCode (a b : Nat) : ZFFormula :=
  let k := max a b + 1
  .all k (.imp (.mem k a) (.mem k b))

@[simp] theorem eval_subsetCode (v : Nat → W) (a b : Nat) :
    (subsetCode a b).eval m v ↔ ZFOrdinal.Subset m (v a) (v b) := by
  have ha : a ≠ max a b + 1 := by omega
  have hb : b ≠ max a b + 1 := by omega
  simp [subsetCode,ZFOrdinal.Subset,update,ha,hb]

-- Fixed names: 0 = upper index, 1 = graph; 2 = lower index,
-- 3 = lower value, 4 = upper value.
def monotoneCode : ZFFormula := .all 2 (.all 3 (.all 4
  (.imp ((.mem 2 0 : ZFFormula).disj (.eq 2 0))
    (.imp (edgeCode 1 2 3) (.imp (edgeCode 1 0 4) (subsetCode 3 4))))))

@[simp] theorem eval_monotoneCode (v : Nat → W) :
    monotoneCode.eval m v ↔ ∀ i x y, AtMost m i (v 0) →
      Edge m (v 1) i x → Edge m (v 1) (v 0) y → ZFOrdinal.Subset m x y := by
  simp [monotoneCode,AtMost,update]

theorem run_monotone (h : ZFCAxioms m) {O a n g : W} (hO : IsOmega m O)
    (ha : Transitive m a) (hn : m n O) (hg : Run (powersetStep h) (zero h) a n g) :
    ∀ j, m j O → ∀ i x y, AtMost m i j → Edge m g i x → Edge m g j y → ZFOrdinal.Subset m x y := by
  let v : Nat → W := fun _ => g
  have hv (j : W) : monotoneCode.eval m (update v 0 j) ↔
      ∀ i x y, AtMost m i j → Edge m g i x → Edge m g j y → ZFOrdinal.Subset m x y := by
    simp [v,update]
  have same {i x y : W} (hx : Edge m g i x) (hy : Edge m g i y) : ZFOrdinal.Subset m x y := by
    obtain ⟨z,_,hu⟩ := hg.2.1 i (hg.2.2.1 _ _ hx)
    have e := (hu x hx).trans (hu y hy).symm
    intro w hw
    exact e ▸ hw
  have hb : monotoneCode.eval m (update v 0 (zero h)) := by
    apply (hv _).mpr
    intro i x y hi hx hy
    have e : i = zero h := hi.elim (fun hh => False.elim (zero_spec h i hh)) id
    subst i
    exact same hx hy
  have hs (j : W) (hjO : m j O) (ih : monotoneCode.eval m (update v 0 j)) :
      monotoneCode.eval m (update v 0 (succ h j)) := by
    apply (hv _).mpr
    intro i x y hi hx hy
    rcases hi with hi | he
    · have hj := predecessor_below h (omega_member_ordinal h hO n hn) (hg.2.2.1 _ _ hy)
      obtain ⟨z,hz,_⟩ := hg.2.1 j (Or.inl hj)
      have hsub := (hv j).mp ih i x z ((succ_spec h j i).mp hi) hx hz
      have hzy := subset_power (run_transitive h hO ha hn hg j hjO z hz)
        (hg.2.2.2 j (succ h j) z y hj (succ_spec h j) hz hy)
      exact fun w hw => hzy w (hsub w hw)
    · subst i
      exact same hx hy
  intro j hj
  exact (hv j).mp (formula_induction h hO monotoneCode v 0 hb hs j hj)

/-- Values from different finite witnesses are monotone on the internal
    natural ordering. Agreement of runs is used to move the lower value
    into the computation through the upper endpoint. -/
theorem value_monotone (h : ZFCAxioms m) {O a i j x y : W} (hO : IsOmega m O)
    (ha : Transitive m a) (hiO : m i O) (hjO : m j O) (hij : AtMost m i j)
    (hx : Value (powersetStep h) (zero h) a i x) (hy : Value (powersetStep h) (zero h) a j y) :
    ZFOrdinal.Subset m x y := by
  obtain ⟨g,hg,hgx⟩ := hx
  obtain ⟨q,hq,hqy⟩ := hy
  obtain ⟨z,hz,_⟩ := hq.2.1 i hij
  have e := run_agree h (powersetStep h) hO hiO hjO hg hq i hiO x z hgx hz
  exact e.symm ▸ run_monotone h hO ha hjO hq j hjO i z y hij hz hqy

/-- First-order stage membership, with the input index in slot 0 and the
    member in slot 1. The base and zero are the fixed high parameters 11
    and 12. Its meaning is membership in the unique iterated powerset. -/
def stageCode (S : Step m) : ZFFormula := .ex 2
  ((ZFCode.inst2 (valueCode S) 0 4 0 2).conj (.mem 1 2))

@[simp] theorem eval_stageCode (S : Step m) (v : Nat → W) :
    (stageCode S).eval m v ↔ ∃ y, Value S (v 12) (v 11) (v 0) y ∧ m (v 1) y := by
  simp [stageCode,ZFCode.params,ZFCode.high,update]

def StageMember (h : ZFCAxioms m) (a i x : W) : Prop :=
  ∃ y, Value (powersetStep h) (zero h) a i y ∧ m x y

theorem stageMember_mono (h : ZFCAxioms m) {O a : W} (hO : IsOmega m O) (ha : Transitive m a) :
    ∀ i j, m i O → m j O → AtMost m i j → ∀ x, StageMember h a i x → StageMember h a j x := by
  intro i j hi hj hij x hx
  obtain ⟨y,hy,hxy⟩ := hx
  obtain ⟨z,hz,_⟩ := value_exists_unique h (powersetStep h) hO a j hj
  exact ⟨z,hz,value_monotone h hO ha hi hj hij hy hz x hxy⟩

/-- Supply a concrete definable monotone stage family to the existing
    overspill interface. At this point no rank hierarchy is assumed.
    A later model construction must show that the carrier contains the
    relevant iterates and that the base contains the shifted set universe. -/
noncomputable def powersetRankCut (h : ZFCAxioms m) {O c U a : W} (hO : IsOmega m O)
    (hc : m c O) (hcns : ∀ n, c ≠ numeral h n) (ha : Transitive m a) :
    RankCut (ZFDefinableCut.Carrier m U) (ZFDefinableCut.Carrier m O) := by
  let v : Nat → W := fun i => if i = 12 then zero h else a
  have he (i x : W) : ZFDefinableCut.Stage (m := m) (stageCode (powersetStep h)) v i x ↔
      StageMember h a i x := by simp [ZFDefinableCut.Stage,v,StageMember,update]
  apply ZFDefinableCut.toRankCut h hO hc hcns (stageCode (powersetStep h)) v
  intro i j hi hj hij x hx
  apply (he j x).mpr
  exact stageMember_mono h hO ha i j hi hj (hij.elim Or.inr Or.inl) x ((he i x).mp hx)


/-- A suitable carrier can be described without mentioning rank or ordinal
    arithmetic at all. The conditions below are internal first-order ones. -/
def Closed (m : W → W → Prop) (a : W) : Prop :=
  Transitive m a ∧
  (∀ x y p, m x a → m y a → IsPair m x y p → m p a) ∧
  ∀ x p, m x a → IsPower m x p → m p a

def closedCode : ZFFormula := (transitiveAtCode 0).conj
  ((ZFFormula.all 1 (.all 2 (.all 3 (.imp (.mem 1 0) (.imp (.mem 2 0)
    (.imp (pairCode 1 2 3) (.mem 3 0))))))).conj
      (.all 1 (.all 2 (.imp (.mem 1 0) (.imp (powerCode 1 2) (.mem 2 0))))))

@[simp] theorem eval_closedCode (v : Nat → W) :
    closedCode.eval m v ↔ Closed m (v 0) := by
  simp [closedCode,Closed,update]

theorem succ_in_omega (h : ZFCAxioms m) {O n : W} (hO : IsOmega m O) (hn : m n O) : m (succ h n) O := by
  obtain ⟨k,hk,hks⟩ := hO.1.2 n hn
  exact (succ_unique h hks (succ_spec h n)) ▸ hk

/-- Union of the INTERNAL range of the finite powerset iteration gives a
    transitive set, closed under pairing and powersets of its members,
    and containing the starting transitive set as an element.
    This theorem uses the ZFC Replacement instance in range_exists. -/
theorem closed_hull_exists (h : ZFCAxioms m) {O a : W} (hO : IsOmega m O)
    (ha : Transitive m a) : ∃ b, Closed m b ∧ m a b := by
  obtain ⟨r,hr⟩ := range_exists h (powersetStep h) hO a
  obtain ⟨b,hb⟩ := h.union r
  have hrtr (x : W) (hx : m x r) : Transitive m x := by
    obtain ⟨n,hn,hv⟩ := (hr x).mp hx
    exact power_iterates_transitive h hO ha n hn x hv
  have hrpow (x y : W) (hx : m x r) (hy : IsPower m x y) : m y r := by
    obtain ⟨n,hn,hv⟩ := (hr x).mp hx
    exact (hr y).mpr ⟨succ h n,succ_in_omega h hO hn,
      value_next h (powersetStep h) hO hn hv hy⟩
  have hrb (x : W) (hx : m x r) : m x b := by
    obtain ⟨y,hy⟩ := h.power x
    exact (hb x).mpr ⟨y,hrpow x y hx hy,(hy x).mpr (fun z hz => hz)⟩
  refine ⟨b,⟨?_,?_,?_⟩,hrb a ((hr a).mpr
    ⟨zero h,numeral_in_inductive h hO.1 0,value_zero h (powersetStep h) a⟩)⟩
  · intro x y hx hy
    obtain ⟨z,hz,hxz⟩ := (hb x).mp hx
    exact (hb y).mpr ⟨z,hz,hrtr z hz x y hxz hy⟩
  · intro x y p hx hy hp
    obtain ⟨u,hu,hxu⟩ := (hb x).mp hx
    obtain ⟨v,hv,hyv⟩ := (hb y).mp hy
    obtain ⟨i,hi,huv⟩ := (hr u).mp hu
    obtain ⟨j,hj,hvv⟩ := (hr v).mp hv
    have common : ∃ z, m z r ∧ m x z ∧ m y z := by
      rcases compare h (omega_member_ordinal h hO i hi) (omega_member_ordinal h hO j hj) with he | hlt | hgt
      · exact ⟨v,hv,value_monotone h hO ha hi hj (Or.inr he) huv hvv x hxu,hyv⟩
      · exact ⟨v,hv,value_monotone h hO ha hi hj (Or.inl hlt) huv hvv x hxu,hyv⟩
      · exact ⟨u,hu,hxu,value_monotone h hO ha hj hi (Or.inl hgt) hvv huv y hyv⟩
    obtain ⟨z,hz,hxz,hyz⟩ := common
    obtain ⟨q,hq⟩ := h.power z
    have hpq : m p q := (hq p).mpr (fun w hw => by
      rcases (hp w).mp hw with rfl | rfl
      · exact hxz
      · exact hyz)
    exact (hb p).mpr ⟨q,hrpow z q hz hq,hpq⟩
  · intro x p hx hp
    obtain ⟨z,hz,hxz⟩ := (hb x).mp hx
    obtain ⟨q,hq⟩ := h.power z
    obtain ⟨w,hw⟩ := h.power q
    have hpq : ZFOrdinal.Subset m p q := by
      intro y hy
      apply (hq y).mpr
      intro t ht
      exact hrtr z hz x t hxz ((hp y).mp hy t ht)
    exact (hb p).mpr ⟨w,hrpow q w (hrpow z q hz hq) hw,(hw p).mpr hpq⟩

/-- If a transitive carrier is closed under powersets of its members, all
    internally finite powerset iterates of any member belong to the
    carrier. This uses a formula with the carrier as an ordinary parameter. -/
def staysCode (S : Step m) : ZFFormula := .all 4 (.imp (valueCode S) (.mem 4 5))

@[simp] theorem eval_staysCode (S : Step m) (v : Nat → W) :
    (staysCode S).eval m v ↔ ∀ x, Value S (v 2) (v 1) (v 0) x → m x (v 5) := by
  simp [staysCode,update]

theorem iterates_in_closed (h : ZFCAxioms m) {O a b : W} (hO : IsOmega m O)
    (hb : Closed m b) (ha : m a b) :
    ∀ n, m n O → ∀ x, Value (powersetStep h) (zero h) a n x → m x b := by
  let S := powersetStep h
  let v : Nat → W := fun i => if i = 2 then zero h else if i = 5 then b else a
  have hv (n : W) : (staysCode S).eval m (update v 0 n) ↔
      ∀ x, Value S (zero h) a n x → m x b := by simp [v,update]
  have hz : m (zero h) O := numeral_in_inductive h hO.1 0
  have hbase : (staysCode S).eval m (update v 0 (zero h)) := by
    apply (hv _).mpr
    intro x hx
    obtain ⟨y,_,hu⟩ := value_exists_unique h S hO a (zero h) hz
    have e := (hu x hx).trans (hu a (value_zero h S a)).symm
    exact e.symm ▸ ha
  have hs (n : W) (hn : m n O) (ih : (staysCode S).eval m (update v 0 n)) :
      (staysCode S).eval m (update v 0 (succ h n)) := by
    apply (hv _).mpr
    intro x hx
    obtain ⟨y,hy,_⟩ := value_exists_unique h S hO a n hn
    obtain ⟨z,hzrel⟩ := h.power y
    have hzval := value_next h S hO hn hy hzrel
    obtain ⟨w,_,hu⟩ := value_exists_unique h S hO a (succ h n) (succ_in_omega h hO hn)
    have e := (hu x hx).trans (hu z hzval).symm
    exact e.symm ▸ hb.2.2 y z ((hv n).mp ih y hy) hzrel
  intro n hn
  exact (hv n).mp (formula_induction h hO (staysCode S) v 0 hbase hs n hn)

/-- A concrete nonstandard powerset cut inside a closed carrier has all
    of its stages inside that carrier, even at nonstandard indices. -/
theorem stages_in_closed (h : ZFCAxioms m) {O a b : W} (hO : IsOmega m O)
    (hb : Closed m b) (ha : m a b) {n x : W} (hn : m n O)
    (hx : StageMember h a n x) : m x b := by
  obtain ⟨y,hy,hxy⟩ := hx
  exact hb.1 y x (iterates_in_closed h hO hb ha n hn y hy) hxy

end ZFPowerStages
end NFUTopos

end

section

/- NFUTopos/ZFCClosedShift.lean -/
namespace NFUTopos
namespace ZFPowerStages
open ZFNatural ZFOrdinal
universe u
variable {W : Type u} {m : W → W → Prop}

/-- The seed chain uses only internal finite powerset iteration and union,
    rather than the entire transfinite rank hierarchy. -/
noncomputable def closedSeed (h : ZFCAxioms m) {O : W} (hO : IsOmega m O) :
    Nat → {x : W // Closed m x ∧ m O x}
  | 0 => ⟨Classical.choose (closed_hull_exists h hO (omega_transitive h hO)),
      Classical.choose_spec (closed_hull_exists h hO (omega_transitive h hO))⟩
  | n+1 =>
    let a := closedSeed h hO n
    let hex := closed_hull_exists h hO a.property.1.1
    let b := Classical.choose hex
    let hb := Classical.choose_spec hex
    ⟨b,hb.1,hb.1.1 a.val O hb.2 a.property.2⟩

theorem closedSeed_mem (h : ZFCAxioms m) {O : W} (hO : IsOmega m O) (i j : Nat) (hij : i < j) :
    m (closedSeed h hO i).val (closedSeed h hO j).val := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    have hstep : m (closedSeed h hO j).val (closedSeed h hO (j+1)).val :=
      (Classical.choose_spec (closed_hull_exists h hO (closedSeed h hO j).property.1.1)).2
    by_cases e : i = j
    · exact e.symm ▸ hstep
    · exact (closedSeed h hO (j+1)).property.1.1 _ _ hstep (ih i (by omega))

-- Reuse the previous marker and chain requirement types. Only the unary
-- test changes: here it asserts closure, rather than being a limit ordinal.
def closedTestCode : LimitTest → ZFFormula
  | .isLimit => closedCode
  | .aboveOmega => .mem 2 0

theorem closed_seed_exists {W : Type} {m : W → W → Prop} (h : ZFCAxioms m) (rs : List LimitReq) :
    ∃ (fixed : Nat → W) (seed : Nat → W),
      (∀ c, EMRequirement.fixed c ∈ rs → (markerCode c).eval m fixed) ∧
      (∀ a i, EMRequirement.unary a i ∈ rs → ∀ n,
        (closedTestCode a).eval m (fun k => if k = 0 then seed n else fixed k)) ∧
      (∀ b i j (hh : i < j), EMRequirement.binary b i j hh ∈ rs → ∀ n l, n < l →
        (chainCode b).eval m (fun k => if k = 0 then seed n else if k = 1 then seed l else fixed k)) := by
  let rs' : List MarkerReq := .fixed .omega :: limitFixedOnly rs
  obtain ⟨v,_,hv,_,_⟩ := marker_seed_exists h rs'
  let O := v 2
  have hO : IsOmega m O := by
    have hh := hv .omega (by simp [rs'])
    simpa [markerCode,O,update] using hh
  let s := closedSeed h hO
  refine ⟨v,fun n => (s n).val,?_,?_,?_⟩
  · intro c hc
    exact hv c (by simp [rs',limitFixedOnly_mem rs c hc])
  · intro t i _ n
    cases t with
    | isLimit => simpa [closedTestCode] using (s n).property.1
    | aboveOmega => simpa [closedTestCode,O] using (s n).property.2
  · intro b i j hij _ n l hnl
    simpa [chainCode,s] using closedSeed_mem h hO n l hnl

theorem exists_closed_shift_hull (h : HasZFCModel) :
    ∃ V : Type, ∃ M : EMData V, ZFCAxioms M.hmem ∧ M.ShiftInvariant ∧
      (∀ t, (EMRequirement.fixedTest (markerCode t)).Holds M) ∧
      (∀ i, Closed M.hmem (M.indIn i) ∧ M.hmem (M.fixedIn 2) (M.indIn i)) ∧
      (∀ i j, i < j → M.hmem (M.indIn i) (M.indIn j)) := by
  classical
  obtain ⟨W,m,hm⟩ := h
  let z := Classical.choice hm.nonempty
  obtain ⟨V,M,hM,hs,hfixed,hunary,hchain⟩ :=
    EMRequirement.combined_compactness m hm z markerCode closedTestCode chainCode (closed_seed_exists hm)
  refine ⟨V,M,M.hull_zfc hM,hs,hfixed,?_,?_⟩
  · intro i
    have lift (p : ZFFormula) (hp : (EMRequirement.unaryTest p i).Holds M) :
        p.eval M.hmem (fun k => if k = 0 then M.indIn i else M.fixedIn k) := by
      apply (M.elementary _ _).mpr
      have he : (fun k => (if k = 0 then M.indIn i else M.fixedIn k).val) =
          (fun k => M.value ((EMRequirement.unaryTest p i).args k)) := by
        funext k
        by_cases hk : k = 0 <;> simp [hk,EMRequirement.unaryTest,EMData.indIn,EMData.fixedIn,EMData.termIn]
      rw [he]
      exact hp
    exact ⟨by simpa [closedTestCode] using lift _ (hunary .isLimit i),
      by simpa [closedTestCode] using lift _ (hunary .aboveOmega i)⟩
  · intro i j hij
    have hh := hchain () i j hij
    simpa [chainCode,EMRequirement.binaryTest,EMConstraint.Holds,EMData.hmem,EMData.indIn,EMData.termIn] using hh

/-- Alternate source-model endpoint: U, j(U) and B are genuine transitive
    sets closed under pairing and powersets of their members, with
    j(U) in B in U. The model is omega-nonstandard. This avoids the need
    for a full transfinite rank hierarchy at the interpretation stage. -/
theorem exists_closed_shift (h : HasZFCModel) :
    ∃ W : Type, ∃ m : W → W → Prop, ∃ hZ : ZFCAxioms m,
      ∃ j : EMData.MemAutomorphism W m, ∃ O c U B : W,
      IsOmega m O ∧ m c O ∧ (∀ n, c ≠ numeral hZ n) ∧ j.toFun c = c ∧
      Closed m U ∧ Closed m (j.toFun U) ∧ Closed m B ∧ m (j.toFun U) B ∧ m B U := by
  obtain ⟨V,M,hZ,hS,hF,hCl,hchain⟩ := exists_closed_shift_hull h
  let j := M.automorphism hS (-2)
  let U := M.indIn 0
  let B := M.indIn (-1)
  have hj : j.toFun U = M.indIn (-2) := by
    change M.shiftMap (-2) (M.indIn 0) = M.indIn (-2)
    simpa using M.shiftMap_ind hS (-2) 0
  refine ⟨M.Hull,M.hmem,hZ,j,M.fixedIn 2,M.fixedIn 1,U,B,?_,?_,?_,?_,(hCl 0).1,?_,(hCl (-1)).1,?_,hchain (-1) 0 (by decide)⟩
  · simpa [markerCode,update] using marker_hull_eval M hF .omega
  · exact marker_hull_eval M hF .member
  · intro n hn
    have hh := marker_hull_eval M hF (.avoid n)
    change M.fixedIn 1 ≠ M.fixedIn (n+3) at hh
    rw [marker_slots M hZ hF n] at hh
    exact hh hn
  · exact M.shiftMap_fixed hS (-2) 1
  · rw [hj]; exact (hCl (-2)).1
  · rw [hj]; exact hchain (-2) (-1) (by decide)

end ZFPowerStages
end NFUTopos

end

section

/- NFUTopos/ZFCConcrete.lean -/
namespace NFUTopos
namespace ZFCConcrete
open ZFNatural ZFFiniteRecursion ZFPowerStages
universe u
variable {W : Type u} {m : W → W → Prop}

noncomputable def pow (h : ZFCAxioms m) (x : W) : W := Classical.choose (h.power x)
theorem pow_spec (h : ZFCAxioms m) (x : W) : IsPower m x (pow h x) := Classical.choose_spec (h.power x)
theorem pow_unique (h : ZFCAxioms m) {x y : W} (hy : IsPower m x y) : y = pow h x :=
  h.extensionality _ _ (fun z => (hy z).trans (pow_spec h x z).symm)

theorem opair_closed (h : ZFCAxioms m) {a x y : W} (ha : Closed m a) (hx : m x a) (hy : m y a) :
    m (opair h x y) a :=
  ha.2.1 _ _ _ (ha.2.1 _ _ _ hx hx (upair_spec h _ _))
    (ha.2.1 _ _ _ hx hy (upair_spec h _ _)) (upair_spec h _ _)

theorem opair_first (h : ZFCAxioms m) {a x y : W} (ha : ZFOrdinal.Transitive m a)
    (hp : m (opair h x y) a) : m x a := by
  have hs : m (upair h x x) (opair h x y) := upair_mem h _ _
  exact ha _ _ (ha _ _ hp hs) (upair_mem h x x)

/-- All parameters below belong to a single model. No extra source-model
    assumptions beyond the closed-shift theorem are intended. -/
structure Data (m : W → W → Prop) where
  zfc : ZFCAxioms m
  j : EMData.MemAutomorphism W m
  O : W
  c : W
  U : W
  B : W
  omega : IsOmega m O
  nonstd_mem : m c O
  nonstd : ∀ n, c ≠ numeral zfc n
  Uclosed : Closed m U
  Bclosed : Closed m B
  Vclosed : Closed m (j.toFun U)
  VB : m (j.toFun U) B
  BU : m B U

namespace Data
variable (d : Data m)
abbrev V : W := d.j.toFun d.U
noncomputable abbrev S : W := pow d.zfc d.V
abbrev El := ZFDefinableCut.Carrier m d.U

theorem VU : m d.V d.U := d.Uclosed.1 _ _ d.BU d.VB
theorem SB : m d.S d.B := d.Bclosed.2.2 _ _ d.VB (pow_spec d.zfc _)
theorem SU : m d.S d.U := d.Uclosed.1 _ _ d.BU d.SB

theorem inv_mem (x y : W) : m (d.j.invFun x) (d.j.invFun y) ↔ m x y := by
  rw [← d.j.mem_iff (d.j.invFun x) (d.j.invFun y), d.j.right_inv, d.j.right_inv]

theorem image_mem (x y : W) : m (d.j.toFun x) y ↔ m x (d.j.invFun y) := by
  rw [← d.j.mem_iff x (d.j.invFun y), d.j.right_inv]

theorem subset_in_carrier {a x : W} (ha : Closed m a) (hsub : ZFOrdinal.Subset m x a)
    (hpa : m (pow d.zfc a) d.U) : m x d.U :=
  d.Uclosed.1 _ _ hpa ((pow_spec d.zfc a x).mpr hsub)

noncomputable def tag (x : W) : W := opair d.zfc d.V x
noncomputable def pairVal (x y : W) : W := d.tag (opair d.zfc x y)

theorem tag_in {a x : W} (ha : Closed m a) (hv : m d.V a) (hx : m x a) : m (d.tag x) a :=
  opair_closed d.zfc ha hv hx

theorem pair_in {a x y : W} (ha : Closed m a) (hv : m d.V a) (hx : m x a) (hy : m y a) :
    m (d.pairVal x y) a := d.tag_in ha hv (opair_closed d.zfc ha hx hy)

theorem tag_not_set (x : W) : ¬ m (d.tag x) d.S := by
  intro hx
  have hs : ZFOrdinal.Subset m (d.tag x) d.V := (pow_spec d.zfc _ _).mp hx
  have hsingle : m (upair d.zfc d.V d.V) d.V := hs _ (upair_mem d.zfc _ _)
  exact no_self_mem d.zfc d.V (d.Vclosed.1 _ _ hsingle (upair_mem d.zfc _ _))

noncomputable def code (x : d.El) : d.El := ⟨d.tag x.val,d.tag_in d.Uclosed d.VU x.property⟩
noncomputable def pair (x y : d.El) : d.El := ⟨d.pairVal x.val y.val,d.pair_in d.Uclosed d.VU x.property y.property⟩
noncomputable def signature : Signature d.El where
  isSet a := m a.val d.S
  mem x a := m a.val d.S ∧ m (d.j.toFun x.val) a.val
  pair := d.pair

noncomputable def cut : RankCut d.El (ZFDefinableCut.Carrier m d.O) :=
  powersetRankCut d.zfc d.omega d.nonstd_mem d.nonstd d.Bclosed.1

noncomputable def stageSet (n : Nat) : W := Nat.rec d.B (fun _ x => pow d.zfc x) n

theorem stage_value (n : Nat) : Value (powersetStep d.zfc) (zero d.zfc) d.B (numeral d.zfc n) (d.stageSet n) := by
  induction n with
  | zero => exact value_zero d.zfc (powersetStep d.zfc) d.B
  | succ n ih =>
    exact value_next d.zfc (powersetStep d.zfc) d.omega
      (numeral_in_inductive d.zfc d.omega.1 n) ih (pow_spec d.zfc _)

theorem stage_iff (n : Nat) (x : d.El) : d.cut.stage (d.cut.std n) x ↔ m x.val (d.stageSet n) := by
  have he : d.cut.stage (d.cut.std n) x ↔ StageMember d.zfc d.B (numeral d.zfc n) x.val := by
    simp [cut,powersetRankCut,ZFDefinableCut.toRankCut,ZFDefinableCut.Stage,StageMember,update]
  rw [he]
  constructor
  · rintro ⟨y,hy,hxy⟩
    obtain ⟨z,_,hu⟩ := value_exists_unique d.zfc (powersetStep d.zfc) d.omega d.B _
      (numeral_in_inductive d.zfc d.omega.1 n)
    exact ((hu y hy).trans (hu _ (d.stage_value n)).symm) ▸ hxy
  · intro hx; exact ⟨_,d.stage_value n,hx⟩

theorem stage_trans (n : Nat) : ZFOrdinal.Transitive m (d.stageSet n) :=
  power_iterates_transitive d.zfc d.omega d.Bclosed.1 _
    (numeral_in_inductive d.zfc d.omega.1 n) _ (d.stage_value n)

theorem stage_in_U (n : Nat) : m (d.stageSet n) d.U :=
  iterates_in_closed d.zfc d.omega d.Uclosed d.BU _
    (numeral_in_inductive d.zfc d.omega.1 n) _ (d.stage_value n)

theorem stage_step (n : Nat) {x : W} (hx : m x (d.stageSet n)) : m x (d.stageSet (n+1)) :=
  subset_power (d.stage_trans n) (pow_spec d.zfc _) x hx

theorem stage_mono_std {n k : Nat} (hn : n ≤ k) {x : W} (hx : m x (d.stageSet n)) : m x (d.stageSet k) := by
  induction k with
  | zero =>
    have e : n = 0 := by omega
    simpa [e] using hx
  | succ k ih =>
    by_cases e : n = k+1
    · simpa [e] using hx
    · exact d.stage_step k (ih (by omega))

theorem tag_stage (n : Nat) {x : W} (hx : m x (d.stageSet n)) : m (d.tag x) (d.stageSet (n+2)) := by
  have hv := d.stage_mono_std (n := 0) (k := n) (Nat.zero_le n) d.VB
  have pair_step (a b : W) (ha : m a (d.stageSet n)) (hb : m b (d.stageSet n)) :
      m (upair d.zfc a b) (d.stageSet (n+1)) :=
    (pow_spec d.zfc _ _).mpr (fun z hz => ((upair_spec d.zfc a b z).mp hz).elim
      (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb))
  apply (pow_spec d.zfc _ _).mpr
  intro z hz
  rcases (upair_spec d.zfc _ _ z).mp hz with e | e
  · exact e.symm ▸ pair_step _ _ hv hv
  · exact e.symm ▸ pair_step _ _ hv hx

theorem pair_stage (n : Nat) {x y : W} (hx : m x (d.stageSet n)) (hy : m y (d.stageSet n)) :
    m (d.pairVal x y) (d.stageSet (n+4)) := by
  have hi : m (opair d.zfc x y) (d.stageSet (n+2)) := by
    apply (pow_spec d.zfc _ _).mpr
    intro z hz
    rcases (upair_spec d.zfc _ _ z).mp hz with e | e
    · subst z
      exact (pow_spec d.zfc _ _).mpr (fun w hw => ((upair_spec d.zfc x x w).mp hw).elim
        (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hx))
    · subst z
      exact (pow_spec d.zfc _ _).mpr (fun w hw => ((upair_spec d.zfc x y w).mp hw).elim
        (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy))
  exact d.tag_stage (n+2) hi

/-- Exact internal extension and NFU set representation. -/
theorem represent (X : d.El → Prop) : d.cut.internal X ↔
    ∃ a, d.signature.isSet a ∧ ∀ x, d.signature.mem x a ↔ X x := by
  constructor
  · rintro ⟨b,hb⟩
    have hs : m (d.j.toFun b) d.S := by
      apply (pow_spec d.zfc _ _).mpr
      intro z hz
      obtain ⟨x,hx,hX⟩ := (hb (d.j.invFun z)).mp ((d.j.mem_iff _ _).mp (by simpa [d.j.right_inv] using hz))
      have hmem : m (d.j.invFun z) d.U := hx ▸ x.property
      have hm := (d.j.mem_iff _ _).mpr hmem
      simpa [d.j.right_inv] using hm
    let a : d.El := ⟨d.j.toFun b,d.Uclosed.1 _ _ d.SU hs⟩
    refine ⟨a,hs,?_⟩
    intro x
    change (m a.val d.S ∧ m (d.j.toFun x.val) a.val) ↔ X x
    constructor
    · intro h
      obtain ⟨y,hy,hY⟩ := (hb x.val).mp ((d.j.mem_iff _ _).mp h.2)
      exact (Subtype.ext hy : y = x) ▸ hY
    · intro h; exact ⟨hs,(d.j.mem_iff _ _).mpr ((hb x.val).mpr ⟨x,rfl,h⟩)⟩
  · rintro ⟨a,ha,hX⟩
    refine ⟨d.j.invFun a.val,?_⟩
    intro x
    constructor
    · intro hx
      have hjx := (d.image_mem x a.val).mpr hx
      have hxU : m x d.U := (d.j.mem_iff _ _).mp ((pow_spec d.zfc _ _).mp ha _ hjx)
      exact ⟨⟨x,hxU⟩,rfl,(hX _).mp ⟨ha,hjx⟩⟩
    · rintro ⟨z,rfl,hz⟩
      exact (d.image_mem _ _).mp ((hX z).mpr hz).2

/-- Any first-order definable trace on U is an exact internal subset. -/
theorem internal_sep (p : ZFFormula) (v : Nat → W) (i : Nat) :
    d.cut.internal (fun x => p.eval m (update v i x.val)) := by
  obtain ⟨a,ha⟩ := d.zfc.separation p v i d.U
  refine ⟨a,?_⟩
  intro x
  constructor
  · intro hx; exact ⟨⟨x,((ha x).mp hx).1⟩,rfl,((ha x).mp hx).2⟩
  · rintro ⟨z,rfl,hz⟩; exact (ha _).mpr ⟨z.property,hz⟩


/-- A definable subset, expressed with slot zero as the free argument. -/
theorem internal_of_formula (X : d.El → Prop) (p : ZFFormula) (v : Nat → W)
    (hp : ∀ x : d.El, p.eval m (update v 0 x.val) ↔ X x) : d.cut.internal X := by
  have e : (fun x : d.El => p.eval m (update v 0 x.val)) = X :=
    funext (fun x => propext (hp x))
  rw [← e]
  exact d.internal_sep p v 0

theorem exact_trace (X : d.El → Prop) {b : W}
    (hb : ∀ z, m z b ↔ ∃ x : d.El, x.val = z ∧ X x) (x : d.El) : m x.val b ↔ X x := by
  constructor
  · intro h; obtain ⟨y,hy,hY⟩ := (hb _).mp h
    exact (Subtype.ext hy : y = x) ▸ hY
  · intro h; exact (hb _).mpr ⟨x,rfl,h⟩

/-- First-order formula for a tagged pair, with a fresh local variable. -/
def taggedPairCode (a b marker z : Nat) : ZFFormula :=
  let k := max (max (max a b) marker) z + 1
  .ex k ((opairCode a b k).conj (opairCode marker k z))

theorem eval_opair_eq (h : ZFCAxioms m) (v : Nat → W) (a b z : Nat) :
    (opairCode a b z).eval m v ↔ v z = opair h (v a) (v b) := by
  rw [eval_opairCode]
  exact ⟨opair_unique h,fun e => e.symm ▸ opair_spec h _ _⟩

theorem eval_taggedPair (h : ZFCAxioms m) (v : Nat → W) (a b marker z : Nat) :
    (taggedPairCode a b marker z).eval m v ↔ v z = opair h (v marker) (opair h (v a) (v b)) := by
  let k := max (max (max a b) marker) z + 1
  have ha : a ≠ k := by dsimp [k]; omega
  have hb : b ≠ k := by dsimp [k]; omega
  have hm : marker ≠ k := by dsimp [k]; omega
  have hz : z ≠ k := by dsimp [k]; omega
  change (ZFFormula.ex k ((opairCode a b k).conj (opairCode marker k z))).eval m v ↔ _
  simp only [ZFFormula.eval_ex,ZFFormula.eval_conj,eval_opair_eq h,update,ha,hb,hm,hz,if_false,if_true]
  exact ⟨fun ⟨x,e,hx⟩ => e ▸ hx,fun e => ⟨_,rfl,e⟩⟩

def graphCode : ZFFormula := .ex 3 (.ex 4
  ((.mem 3 1 : ZFFormula).conj ((opairCode 2 3 4).conj (taggedPairCode 3 4 2 0))))

def productGraphCode : ZFFormula := .ex 4 (.ex 5 (.ex 6 (.ex 7
  ((.mem 4 1 : ZFFormula).conj ((.mem 5 2 : ZFFormula).conj
    ((opairCode 3 4 6).conj ((opairCode 3 5 7).conj (taggedPairCode 6 7 3 0))))))))

def incidenceCode : ZFFormula := .ex 4 (.ex 5
  ((.mem 4 2 : ZFFormula).conj ((.mem 5 1 : ZFFormula).conj
    ((.mem 5 4 : ZFFormula).conj (taggedPairCode 4 5 3 0)))))

theorem graph_internal (X : d.El → Prop) (hX : d.cut.internal X) :
    d.cut.internal (fun z => ∃ x, X x ∧ z = d.pair x (d.code x)) := by
  obtain ⟨b,hb⟩ := hX
  let v : Nat → W := fun i => if i = 1 then b else d.V
  apply d.internal_of_formula _ graphCode v
  intro z
  have he : graphCode.eval m (update v 0 z.val) ↔
      ∃ x y : W, m x b ∧ y = d.tag x ∧ z.val = d.pairVal x y := by
    simp [graphCode,ZFFormula.eval,eval_opair_eq d.zfc,eval_taggedPair d.zfc,v,update,tag,pairVal]
  rw [he]
  constructor
  · rintro ⟨x,y,hx,rfl,hz⟩
    obtain ⟨a,ha,hA⟩ := (hb x).mp hx
    subst x
    exact ⟨a,hA,Subtype.ext hz⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a.val,_,(hb _).mpr ⟨a,rfl,ha⟩,rfl,rfl⟩

theorem product_internal (X Y : d.El → Prop) (hX : d.cut.internal X) (hY : d.cut.internal Y) :
    d.cut.internal (fun z => ∃ x y, X x ∧ Y y ∧ z = d.pair (d.code x) (d.code y)) := by
  obtain ⟨b,hb⟩ := hX
  obtain ⟨c,hc⟩ := hY
  let v : Nat → W := fun i => if i = 1 then b else if i = 2 then c else d.V
  apply d.internal_of_formula _ productGraphCode v
  intro z
  have he : productGraphCode.eval m (update v 0 z.val) ↔
      ∃ x y a e : W, m x b ∧ m y c ∧ a = d.tag x ∧ e = d.tag y ∧ z.val = d.pairVal a e := by
    simp [productGraphCode,ZFFormula.eval,eval_opair_eq d.zfc,eval_taggedPair d.zfc,v,update,tag,pairVal]
  rw [he]
  constructor
  · rintro ⟨x,y,a,e,hx,hy,rfl,rfl,hz⟩
    obtain ⟨x',hx',hX'⟩ := (hb x).mp hx
    obtain ⟨y',hy',hY'⟩ := (hc y).mp hy
    subst x; subst y
    exact ⟨x',y',hX',hY',Subtype.ext hz⟩
  · rintro ⟨x,y,hx,hy,rfl⟩
    exact ⟨x.val,y.val,_,_,(hb _).mpr ⟨x,rfl,hx⟩,(hc _).mpr ⟨y,rfl,hy⟩,rfl,rfl,rfl⟩

theorem incidence_internal (X Y : d.El → Prop) (hX : d.cut.internal X) (hY : d.cut.internal Y) :
    d.cut.internal (fun z => ∃ e a, Y e ∧ X a ∧ m a.val e.val ∧ z = d.pair e a) := by
  obtain ⟨b,hb⟩ := hX
  obtain ⟨c,hc⟩ := hY
  let v : Nat → W := fun i => if i = 1 then b else if i = 2 then c else d.V
  apply d.internal_of_formula _ incidenceCode v
  intro z
  have he : incidenceCode.eval m (update v 0 z.val) ↔
      ∃ e a : W, m e c ∧ m a b ∧ m a e ∧ z.val = d.pairVal e a := by
    simp [incidenceCode,ZFFormula.eval,eval_taggedPair d.zfc,v,update,pairVal,tag]
  rw [he]
  constructor
  · rintro ⟨e,a,he,ha,hm,hz⟩
    obtain ⟨e',he',hY'⟩ := (hc e).mp he
    obtain ⟨a',ha',hX'⟩ := (hb a).mp ha
    subst e; subst a
    exact ⟨e',a',hY',hX',hm,Subtype.ext hz⟩
  · rintro ⟨e,a,hey,ha,hm,rfl⟩
    exact ⟨e.val,a.val,(hc _).mpr ⟨e,rfl,hey⟩,(hb _).mpr ⟨a,rfl,ha⟩,hm,rfl⟩

theorem bounded_subset (X : d.El → Prop) (hX : d.cut.Bounded X) {b : W}
    (hb : ∀ z, m z b ↔ ∃ x : d.El, x.val = z ∧ X x) : ∃ n, ZFOrdinal.Subset m b (d.stageSet n) := by
  obtain ⟨n,hn⟩ := hX
  refine ⟨n,?_⟩
  intro z hz
  obtain ⟨x,rfl,hx⟩ := (hb z).mp hz
  exact (d.stage_iff n x).mp (hn x hx)

theorem ambient_represent (X : d.El → Prop) (hX : d.cut.internal X) (hB : d.cut.Bounded X) :
    ∃ e : d.El, ∀ a : d.El, m a.val e.val ↔ X a := by
  obtain ⟨b,hb⟩ := hX
  obtain ⟨n,hn⟩ := d.bounded_subset X hB hb
  have hbu : m b d.U := d.Uclosed.1 _ _ (d.stage_in_U (n+1)) ((pow_spec d.zfc _ _).mpr hn)
  exact ⟨⟨b,hbu⟩,d.exact_trace X hb⟩

theorem power_bounded (X : d.El → Prop) (hB : d.cut.Bounded X) :
    d.cut.Bounded (fun e => ∀ a : d.El, m a.val e.val → X a) := by
  obtain ⟨n,hn⟩ := hB
  refine ⟨n+1,?_⟩
  intro e he
  apply (d.stage_iff (n+1) e).mpr
  apply (pow_spec d.zfc _ _).mpr
  intro a ha
  have hau : m a d.U := d.Uclosed.1 _ _ e.property ha
  exact (d.stage_iff n ⟨a,hau⟩).mp (hn _ (he ⟨a,hau⟩ ha))

theorem power_internal (X : d.El → Prop) (hX : d.cut.internal X) (hB : d.cut.Bounded X) :
    d.cut.internal (fun e => ∀ a : d.El, m a.val e.val → X a) := by
  obtain ⟨b,hb⟩ := hX
  obtain ⟨n,hn⟩ := d.bounded_subset X hB hb
  refine ⟨pow d.zfc b,?_⟩
  intro z
  constructor
  · intro hz
    have hsub := (pow_spec d.zfc b z).mp hz
    have hzu : m z d.U := d.Uclosed.1 _ _ (d.stage_in_U (n+1))
      ((pow_spec d.zfc _ _).mpr (fun a ha => hn a (hsub a ha)))
    exact ⟨⟨z,hzu⟩,rfl,fun a ha => (d.exact_trace X hb a).mp (hsub _ ha)⟩
  · rintro ⟨e,rfl,he⟩
    apply (pow_spec d.zfc _ _).mpr
    intro a ha
    have hau : m a d.U := d.Uclosed.1 _ _ e.property ha
    exact (d.exact_trace X hb ⟨a,hau⟩).mpr (he ⟨a,hau⟩ ha)

theorem code_closed (x : d.El) (hx : d.cut.domain x) : d.cut.domain (d.code x) := by
  obtain ⟨n,hn⟩ := hx
  exact ⟨n+2,(d.stage_iff (n+2) _).mpr (d.tag_stage n ((d.stage_iff n x).mp hn))⟩

theorem pair_closed (x y : d.El) (hx : d.cut.domain x) (hy : d.cut.domain y) : d.cut.domain (d.pair x y) := by
  obtain ⟨n,hn⟩ := hx
  obtain ⟨k,hk⟩ := hy
  exact ⟨max n k + 4,(d.stage_iff _ _).mpr (d.pair_stage (max n k)
    (d.stage_mono_std (Nat.le_max_left n k) ((d.stage_iff n x).mp hn))
    (d.stage_mono_std (Nat.le_max_right n k) ((d.stage_iff k y).mp hk)))⟩

/-- Concrete same-model instance: no new mathematical assumptions. -/
noncomputable def presentation : Presentation d.signature d.cut where
  represent := d.represent
  set_in_domain x hx := ⟨0,(d.stage_iff 0 x).mpr (d.Bclosed.1 _ _ d.SB hx)⟩
  all_pairs_empty x y := fun z hz => d.tag_not_set _ hz.1
  pair_injective a b c e h := by
    have he := congrArg Subtype.val h
    have hi := opair_inj d.zfc (opair_inj d.zfc he).2
    exact ⟨Subtype.ext hi.1,Subtype.ext hi.2⟩
  code := d.code
  code_injective x y h := by
    have he : d.tag x.val = d.tag y.val := congrArg Subtype.val h
    exact Subtype.ext (opair_inj d.zfc he).2
  code_empty x := fun z hz => d.tag_not_set _ hz.1
  code_closed := d.code_closed
  pair_closed := d.pair_closed
  graph_internal := d.graph_internal
  coded_product_internal := d.product_internal
  ambientMem a b := m a.val b.val
  ambient_ext e f h := by
    apply Subtype.ext
    apply d.zfc.extensionality
    intro a
    constructor
    · intro ha; exact (h ⟨a,d.Uclosed.1 _ _ e.property ha⟩).mp ha
    · intro ha; exact (h ⟨a,d.Uclosed.1 _ _ f.property ha⟩).mpr ha
  ambient_represent := d.ambient_represent
  power_internal := d.power_internal
  power_bounded := d.power_bounded
  incidence_internal := d.incidence_internal

theorem nonempty : Nonempty d.El := ⟨⟨d.B,d.BU⟩⟩
theorem sethood (x a : d.El) : d.signature.mem x a → d.signature.isSet a := And.left

theorem extensionality (a b : d.El) (ha : d.signature.isSet a) (hb : d.signature.isSet b)
    (h : ∀ x, d.signature.mem x a ↔ d.signature.mem x b) : a = b := by
  apply Subtype.ext
  apply d.zfc.extensionality
  intro z
  constructor
  · intro hz
    have hzV := (pow_spec d.zfc _ _).mp ha z hz
    let x : d.El := ⟨d.j.invFun z,(d.j.mem_iff _ _).mp (by simpa [d.j.right_inv] using hzV)⟩
    have hh : d.signature.mem x a := ⟨ha,by simpa [x,d.j.right_inv] using hz⟩
    simpa [x,d.j.right_inv] using ((h x).mp hh).2
  · intro hz
    have hzV := (pow_spec d.zfc _ _).mp hb z hz
    let x : d.El := ⟨d.j.invFun z,(d.j.mem_iff _ _).mp (by simpa [d.j.right_inv] using hzV)⟩
    have hh : d.signature.mem x b := ⟨hb,by simpa [x,d.j.right_inv] using hz⟩
    simpa [x,d.j.right_inv] using ((h x).mpr hh).2

/-- Obtain the actual parameters from the preceding closed-carrier theorem. -/
theorem exists_data (h : HasZFCModel) : ∃ W : Type, ∃ m : W → W → Prop, Nonempty (Data m) := by
  obtain ⟨W,m,hZ,j,O,c,U,B,hO,hc,hns,_,hU,hV,hB,hVB,hBU⟩ := exists_closed_shift h
  exact ⟨W,m,⟨⟨hZ,j,O,c,U,B,hO,hc,hns,hU,hB,hV,hVB,hBU⟩⟩⟩

end Data
end ZFCConcrete
end NFUTopos

end

section

/- NFUTopos/ZFCConcreteShift.lean -/
namespace NFUTopos
namespace ZFCConcrete
open ZFNatural ZFFiniteRecursion ZFPowerStages Data
universe u
variable {W : Type u} {m : W → W → Prop}

/-- A coherent family of automorphisms; the concrete instance below uses
    the integer shifts of the very same elementary Skolem hull. -/
structure ShiftFrame (d : Data m) where
  move : Int → W → W
  zero : ∀ x, move 0 x = x
  comp : ∀ k l x, move l (move k x) = move (k+l) x
  mem : ∀ k x y, m (move k x) (move k y) ↔ m x y
  one : ∀ x, move (-1) x = d.j.toFun x

namespace ShiftFrame
variable {d : Data m} (s : ShiftFrame d)

theorem inverse (k : Int) (x : W) : s.move (-k) (s.move k x) = x := by
  rw [s.comp,show k + -k = 0 by omega,s.zero]

theorem inj (k : Int) : Function.Injective (s.move k) := by
  intro x y h
  have hh := congrArg (s.move (-k)) h
  simpa only [s.inverse] using hh

theorem onto (k : Int) : Function.Surjective (s.move k) := by
  intro x
  refine ⟨s.move (-k) x,?_⟩
  rw [s.comp,show -k+k=0 by omega,s.zero]

theorem move_upair (k : Int) (a b : W) :
    s.move k (upair d.zfc a b) = upair d.zfc (s.move k a) (s.move k b) := by
  apply upair_unique d.zfc _ (upair_spec d.zfc _ _)
  intro x
  obtain ⟨y,rfl⟩ := s.onto k x
  rw [s.mem,upair_spec d.zfc a b y]
  constructor
  · intro h; exact h.elim (fun e => Or.inl (congrArg (s.move k) e)) (fun e => Or.inr (congrArg (s.move k) e))
  · intro h; exact h.elim (fun e => Or.inl (s.inj k e)) (fun e => Or.inr (s.inj k e))

theorem move_opair (k : Int) (a b : W) :
    s.move k (opair d.zfc a b) = opair d.zfc (s.move k a) (s.move k b) := by
  simp only [opair,s.move_upair]

noncomputable def ambient : AmbientSignature W where
  mem := m
  carrier k x := m x (s.move k d.U)
  setAt k x := m x (s.move k d.S)
  pairAt k x y := opair d.zfc (s.move k d.V) (opair d.zfc x y)

def enc (k : Int) (x : d.El) : W := s.move k x.val

theorem enc_inj (k : Int) (a b : d.El) : s.enc k a = s.enc k b → a = b :=
  fun h => Subtype.ext (s.inj k h)

theorem in_carrier (k : Int) (x : d.El) : s.ambient.carrier k (s.enc k x) :=
  (s.mem k x.val d.U).mpr x.property

theorem onto_carrier (k : Int) (z : W) (hz : s.ambient.carrier k z) : ∃ x : d.El, s.enc k x = z := by
  obtain ⟨x,rfl⟩ := s.onto k z
  exact ⟨⟨x,(s.mem k x d.U).mp hz⟩,rfl⟩

theorem pair_law (k : Int) (a b : d.El) :
    s.ambient.pairAt k (s.enc k a) (s.enc k b) = s.enc k (d.signature.pair a b) := by
  change opair d.zfc (s.move k d.V) (opair d.zfc (s.move k a.val) (s.move k b.val)) =
    s.move k (opair d.zfc d.V (opair d.zfc a.val b.val))
  rw [s.move_opair,s.move_opair]

theorem set_law (k : Int) (a : d.El) : d.signature.isSet a ↔ s.ambient.setAt k (s.enc k a) :=
  (s.mem k a.val d.S).symm

theorem mem_law (k : Int) (a b : d.El) : d.signature.mem a b ↔
    s.ambient.mem (s.enc k a) (s.enc (k+1) b) ∧ s.ambient.setAt (k+1) (s.enc (k+1) b) := by
  have he : s.move (k+1) (d.j.toFun a.val) = s.move k a.val := by
    rw [← s.one,s.comp,show (-1:Int)+(k+1)=k by omega]
  change (m b.val d.S ∧ m (d.j.toFun a.val) b.val) ↔
    m (s.move k a.val) (s.move (k+1) b.val) ∧ m (s.move (k+1) b.val) (s.move (k+1) d.S)
  rw [← he,s.mem,s.mem]
  exact and_comm

/-- Transfer of an internally defined subset of the shifted carrier back
    to U is an internal subset, because the automorphism acts on the
    representing set itself. This is not an assertion that the graph of
    the external automorphism is internal. -/
theorem pullback_internal (k : Int) (p : ZFFormula) (v : Nat → W) (i : Nat) :
    d.cut.internal (fun x => p.eval m (update v i (s.enc k x))) := by
  obtain ⟨b,hb⟩ := d.zfc.separation p v i (s.move k d.U)
  refine ⟨s.move (-k) b,?_⟩
  intro x
  have he : m x (s.move (-k) b) ↔ m (s.move k x) b := by
    rw [← s.mem k x (s.move (-k) b),s.comp,show -k+k=0 by omega,s.zero]
  rw [he,hb,s.mem]
  constructor
  · rintro ⟨hx,hp⟩; exact ⟨⟨x,hx⟩,rfl,hp⟩
  · rintro ⟨z,rfl,hz⟩; exact ⟨z.property,hz⟩

end ShiftFrame

/-- Same hull, same parameters, and the entire coherent integer action.
    The factor two corresponds to choosing j to shift down two positions. -/
theorem exists_shift_frame (h : HasZFCModel) :
    ∃ W : Type, ∃ m : W → W → Prop, ∃ d : Data m, Nonempty (ShiftFrame d) := by
  obtain ⟨W,M,hZ,hS,hF,hCl,hchain⟩ := exists_closed_shift_hull h
  let j := M.automorphism hS (-2)
  let U := M.indIn 0
  let B := M.indIn (-1)
  have hj : j.toFun U = M.indIn (-2) := by
    change M.shiftMap (-2) (M.indIn 0) = M.indIn (-2)
    simpa using M.shiftMap_ind hS (-2) 0
  have hO : IsOmega M.hmem (M.fixedIn 2) := by
    simpa [markerCode,update] using marker_hull_eval M hF .omega
  have hc : M.hmem (M.fixedIn 1) (M.fixedIn 2) := marker_hull_eval M hF .member
  have hns : ∀ n, M.fixedIn 1 ≠ numeral hZ n := by
    intro n hn
    have hh := marker_hull_eval M hF (.avoid n)
    change M.fixedIn 1 ≠ M.fixedIn (n+3) at hh
    rw [marker_slots M hZ hF n] at hh
    exact hh hn
  let d : Data M.hmem :=
    ⟨hZ,j,M.fixedIn 2,M.fixedIn 1,U,B,hO,hc,hns,(hCl 0).1,(hCl (-1)).1,
      by rw [hj]; exact (hCl (-2)).1,
      by rw [hj]; exact hchain (-2) (-1) (by decide),hchain (-1) 0 (by decide)⟩
  refine ⟨M.Hull,M.hmem,d,⟨⟨fun k => M.shiftMap (2*k),?_,?_,?_,?_⟩⟩⟩
  · intro x; simpa using M.shiftMap_zero hS x
  · intro k l x
    rw [M.shiftMap_comp hS,show 2*k+2*l=2*(k+l) by omega]
  · intro k x y; exact M.shiftMap_mem hS (2*k) x y
  · intro x; rfl

end ZFCConcrete
end NFUTopos

end

section

/- NFUTopos/ZFCConcreteTranslation.lean -/
namespace NFUTopos
namespace ZFCConcrete
namespace ShiftFrame
open ZFFormula Data
universe u
variable {W : Type u} {m : W → W → Prop} {d : Data m}
variable (s : ShiftFrame d)

-- The five residue classes distinguish original variables, the three
-- families of fixed source-model parameters, and bound scratch variables.
def intIndex : Int → Nat
  | .ofNat n => 2*n
  | .negSucc n => 2*n+1

def indexInt (n : Nat) : Int := if n%2=0 then .ofNat (n/2) else .negSucc (n/2)

theorem indexInt_intIndex (k : Int) : indexInt (intIndex k) = k := by
  cases k with
  | ofNat n =>
    have h₁ : (2*n)%2=0 := by omega
    have h₂ : (2*n)/2=n := by omega
    simp [intIndex,indexInt,h₁,h₂]
  | negSucc n =>
    have h₁ : (2*n+1)%2≠0 := by omega
    have h₂ : (2*n+1)/2=n := by omega
    simp [intIndex,indexInt,h₁,h₂]

def varSlot (i : Nat) : Nat := 5*i
def carrierSlot (k : Int) : Nat := 5*intIndex k+1
def setSlot (k : Int) : Nat := 5*intIndex k+2
def markerSlot (k : Int) : Nat := 5*intIndex k+3

/-- Only these designated parameter slots matter. No restrictions on
    the remaining scratch slots are needed for the translation proof. -/
def Good (v w : Nat → W) : Prop :=
  (∀ i, w (varSlot i) = v i) ∧
  (∀ k, w (carrierSlot k) = s.move k d.U) ∧
  (∀ k, w (setSlot k) = s.move k d.S) ∧
  (∀ k, w (markerSlot k) = s.move k d.V)

noncomputable def extendVal (v : Nat → W) : Nat → W := fun n =>
  if n%5=0 then v (n/5)
  else if n%5=1 then s.move (indexInt (n/5)) d.U
  else if n%5=2 then s.move (indexInt (n/5)) d.S
  else if n%5=3 then s.move (indexInt (n/5)) d.V
  else d.U

theorem slot_div (i r : Nat) (hr : r < 5) : (5*i+r)/5=i := by omega
theorem slot_mod (i r : Nat) (hr : r < 5) : (5*i+r)%5=r := by omega

theorem good_extend (v : Nat → W) : s.Good v (s.extendVal v) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    have h₁ : (5*i)%5=0 := by omega
    have h₂ : (5*i)/5=i := by omega
    simp [extendVal,varSlot,h₁,h₂]
  · intro k
    simp [extendVal,carrierSlot,slot_div _ 1 (by decide),slot_mod _ 1 (by decide),indexInt_intIndex]
  · intro k
    simp [extendVal,setSlot,slot_div _ 2 (by decide),slot_mod _ 2 (by decide),indexInt_intIndex]
  · intro k
    simp [extendVal,markerSlot,slot_div _ 3 (by decide),slot_mod _ 3 (by decide),indexInt_intIndex]

theorem good_scratch {v w : Nat → W} (h : s.Good v w) (r : Nat) (hr : r%5=4) (a : W) :
    s.Good v (update w r a) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    have hn : varSlot i ≠ r := by unfold varSlot; omega
    simpa [update,hn] using h.1 i
  · intro k
    have hn : carrierSlot k ≠ r := by unfold carrierSlot; omega
    simpa [update,hn] using h.2.1 k
  · intro k
    have hn : setSlot k ≠ r := by unfold setSlot; omega
    simpa [update,hn] using h.2.2.1 k
  · intro k
    have hn : markerSlot k ≠ r := by unfold markerSlot; omega
    simpa [update,hn] using h.2.2.2 k

theorem good_var {v w : Nat → W} (h : s.Good v w) (i : Nat) (a : W) :
    s.Good (update v i a) (update w (varSlot i) a) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro j
    by_cases e : j=i
    · subst j; simp [update]
    · have hn : varSlot j ≠ varSlot i := by unfold varSlot; omega
      simpa [update,e,hn] using h.1 j
  · intro k
    have hn : carrierSlot k ≠ varSlot i := by unfold carrierSlot varSlot; omega
    simpa [update,hn] using h.2.1 k
  · intro k
    have hn : setSlot k ≠ varSlot i := by unfold setSlot varSlot; omega
    simpa [update,hn] using h.2.2.1 k
  · intro k
    have hn : markerSlot k ≠ varSlot i := by unfold markerSlot varSlot; omega
    simpa [update,hn] using h.2.2.2 k

/-- Compile a term to a first-order graph with a designated scratch output.
    The two recursive graph tests are in disjoint scopes; their temporary
    bindings may reuse slots without capturing the other test. -/
def termCode : ATerm → Nat → ZFFormula
  | .var i, r => .eq r (varSlot i)
  | .pair k a b, r => .ex (r+5) (.ex (r+10)
      ((termCode a (r+5)).conj ((termCode b (r+10)).conj
        (taggedPairCode (r+5) (r+10) (markerSlot k) r))))

theorem term_code_correct (t : ATerm) (r : Nat) (hr : r%5=4)
    (v w : Nat → W) (hw : s.Good v w) :
    (termCode t r).eval m w ↔ w r = t.eval s.ambient v := by
  induction t generalizing r v w with
  | var i =>
    change w r = w (varSlot i) ↔ w r = v i
    rw [hw.1 i]
  | pair k a b ia ib =>
    have h₁ : (r+5)%5=4 := by omega
    have h₂ : (r+10)%5=4 := by omega
    have h (x y : W) : s.Good v (update (update w (r+5) x) (r+10) y) :=
      s.good_scratch (s.good_scratch hw _ h₁ x) _ h₂ y
    have hr₁ : r ≠ r+5 := by omega
    have hr₂ : r ≠ r+10 := by omega
    have h₁₂ : r+5 ≠ r+10 := by omega
    have hx (x y : W) : update (update w (r+5) x) (r+10) y (r+5) = x := by simp [update,h₁₂]
    have hy (x y : W) : update (update w (r+5) x) (r+10) y (r+10) = y := by simp [update]
    have hz (x y : W) : update (update w (r+5) x) (r+10) y r = w r := by simp [update,hr₁,hr₂]
    simp only [termCode,eval_ex,eval_conj]
    constructor
    · rintro ⟨x,y,ha,hb,hp⟩
      have ea := (ia (r+5) h₁ v _ (h x y)).mp ha
      have eb := (ib (r+10) h₂ v _ (h x y)).mp hb
      rw [hx] at ea
      rw [hy] at eb
      have ep := (eval_taggedPair d.zfc _ _ _ _ _).mp hp
      rw [hz,hx,hy,(h x y).2.2.2 k,ea,eb] at ep
      exact ep
    · intro hp
      let x := a.eval s.ambient v
      let y := b.eval s.ambient v
      refine ⟨x,y,?_,?_,?_⟩
      · apply (ia (r+5) h₁ v _ (h x y)).mpr
        rw [hx]
      · apply (ib (r+10) h₂ v _ (h x y)).mpr
        rw [hy]
      · apply (eval_taggedPair d.zfc _ _ _ _ _).mpr
        rw [hz,hx,hy,(h x y).2.2.2 k]
        exact hp

/-- The common two-term atomic compilation and its semantic lemma. -/
def binaryCode (a b : ATerm) (p : ZFFormula) : ZFFormula :=
  .ex 4 (.ex 9 ((termCode a 4).conj ((termCode b 9).conj p)))

theorem binary_correct (a b : ATerm) (p : ZFFormula) (v w : Nat → W) (hw : s.Good v w)
    (R : W → W → Prop)
    (hp : ∀ x y, p.eval m (update (update w 4 x) 9 y) ↔ R x y) :
    (binaryCode a b p).eval m w ↔ R (a.eval s.ambient v) (b.eval s.ambient v) := by
  have h (x y : W) := s.good_scratch (s.good_scratch hw 4 (by decide) x) 9 (by decide) y
  simp only [binaryCode,eval_ex,eval_conj]
  constructor
  · rintro ⟨x,y,ha,hb,hr⟩
    have ea := (s.term_code_correct a 4 (by decide) v _ (h x y)).mp ha
    have eb := (s.term_code_correct b 9 (by decide) v _ (h x y)).mp hb
    simp [update] at ea eb
    exact ea ▸ eb ▸ (hp x y).mp hr
  · intro hr
    let x := a.eval s.ambient v
    let y := b.eval s.ambient v
    refine ⟨x,y,?_,?_,(hp x y).mpr hr⟩
    · apply (s.term_code_correct a 4 (by decide) v _ (h x y)).mpr
      simp [update,x]
    · apply (s.term_code_correct b 9 (by decide) v _ (h x y)).mpr
      simp [update,y]

/-- Translation of every finite ambient formula, without any occurrence
    of the external automorphism in the object-language formula. -/
def formulaCode : AFormula → ZFFormula
  | .eq a b => binaryCode a b (.eq 4 9)
  | .mem a b => binaryCode a b (.mem 4 9)
  | .isSet k a => .ex 4 ((termCode a 4).conj (.mem 4 (setSlot k)))
  | .bot => .bot
  | .imp p q => .imp (formulaCode p) (formulaCode q)
  | .conj p q => (formulaCode p).conj (formulaCode q)
  | .all i k p => .all (varSlot i) (.imp (.mem (varSlot i) (carrierSlot k)) (formulaCode p))

theorem formula_code_correct (p : AFormula) (v w : Nat → W) (hw : s.Good v w) :
    (formulaCode p).eval m w ↔ p.eval s.ambient v := by
  induction p generalizing v w with
  | eq a b =>
    exact s.binary_correct a b (.eq 4 9) v w hw Eq (fun x y => by simp [ZFFormula.eval,update])
  | mem a b =>
    exact s.binary_correct a b (.mem 4 9) v w hw m (fun x y => by simp [ZFFormula.eval,update])
  | isSet k a =>
    have h (x : W) := s.good_scratch hw 4 (by decide) x
    simp only [formulaCode,eval_ex,eval_conj]
    constructor
    · rintro ⟨x,hx,hmem⟩
      have he := (s.term_code_correct a 4 (by decide) v _ (h x)).mp hx
      simp [update] at he
      change m (update w 4 x 4) (update w 4 x (setSlot k)) at hmem
      rw [(h x).2.2.1 k] at hmem
      simpa [update,he,AFormula.eval,ambient] using hmem
    · intro ha
      let x := a.eval s.ambient v
      refine ⟨x,?_,?_⟩
      · apply (s.term_code_correct a 4 (by decide) v _ (h x)).mpr
        simp [update,x]
      · change m (update w 4 x 4) (update w 4 x (setSlot k))
        rw [(h x).2.2.1 k]
        simpa [update,x,AFormula.eval,ambient] using ha
  | bot => exact Iff.rfl
  | imp p q ip iq =>
    change ((formulaCode p).eval m w → (formulaCode q).eval m w) ↔
      (p.eval s.ambient v → q.eval s.ambient v)
    exact ⟨fun h x => (iq v w hw).mp (h ((ip v w hw).mpr x)),
      fun h x => (iq v w hw).mpr (h ((ip v w hw).mp x))⟩
  | conj p q ip iq =>
    rw [formulaCode,eval_conj]
    exact and_congr (ip v w hw) (iq v w hw)
  | all i k p ih =>
    change (∀ x, m (update w (varSlot i) x (varSlot i)) (update w (varSlot i) x (carrierSlot k)) →
      (formulaCode p).eval m (update w (varSlot i) x)) ↔
      (∀ x, m x (s.move k d.U) → p.eval s.ambient (update v i x))
    constructor
    · intro h x hx
      have hh := s.good_var hw i x
      apply (ih (update v i x) (update w (varSlot i) x) hh).mp
      apply h x
      rw [hh.2.1 k]
      simpa [update] using hx
    · intro h x hx
      have hh := s.good_var hw i x
      apply (ih (update v i x) (update w (varSlot i) x) hh).mpr
      apply h x
      rw [hh.2.1 k] at hx
      simpa [update] using hx

/-- All translated stratified formulas satisfy separation on U. -/
theorem separation (p : AFormula) (v : Nat → W) (i : Nat) (k : Int) :
    d.cut.internal (fun x => p.eval s.ambient (update v i (s.enc k x))) := by
  have h := s.pullback_internal k (formulaCode p) (s.extendVal v) (varSlot i)
  have he : (fun x : d.El => (formulaCode p).eval m (update (s.extendVal v) (varSlot i) (s.enc k x))) =
      (fun x : d.El => p.eval s.ambient (update v i (s.enc k x))) := by
    funext x
    exact propext (s.formula_code_correct p _ _ (s.good_var (s.good_extend v) i (s.enc k x)))
  rw [he] at h
  exact h

noncomputable def shiftData : ShiftData d.signature d.cut.internal W where
  ambient := s.ambient
  enc := s.enc
  enc_inj := s.enc_inj
  in_carrier := s.in_carrier
  onto_carrier := s.onto_carrier
  pair_law := s.pair_law
  set_law := s.set_law
  mem_law := s.mem_law
  separation := s.separation

end ShiftFrame

/-- Exact semantic endpoint, with no additional assumptions on the source
    model. This proof source has not been elaborated or kernel checked. -/
theorem relative_model_consistency_proof : RelativeModelGoal := by
  intro h
  obtain ⟨W,m,d,⟨s⟩⟩ := exists_shift_frame h
  exact target_from_presentation d.presentation s.shiftData d.nonempty d.sethood d.extensionality

end ZFCConcrete
end NFUTopos

end

section

/- NFUTopos/DeductiveSpec.lean -/
/- Frozen V0.8 syntax and deductive specification. Auxiliary parameter
constants are distinct from bound variables. All consistency definitions use
finite syntactic tableaux; they do not quantify over models. -/
namespace NFUTopos.Deductive
universe u

inductive T where
  | var : Nat → T
  | par : Nat → T
  | pair : T → T → T
  deriving DecidableEq, Encodable

inductive P where
  | eq : T → T → P
  | mem : T → T → P
  | isSet : T → P
  | code : T → T → P
  | bot : P
  | imp : P → P → P
  | all : Nat → P → P
  deriving DecidableEq, Encodable

structure Interpretation (U : Type u) where
  mem : U → U → Prop
  isSet : U → Prop
  pair : U → U → U
  code : U → U → Prop

def Interpretation.ofExpansion {U : Type u} (N : Expansion U) : Interpretation U :=
  ⟨N.mem, N.isSet, N.pair, N.F⟩

def Interpretation.ofZF {U : Type u} (m : U → U → Prop) : Interpretation U :=
  ⟨m, fun _ => False, fun x _ => x, fun _ _ => False⟩

namespace T

def eval {U : Type u} (I : Interpretation U) (v c : Nat → U) : T → U
  | .var i => v i
  | .par i => c i
  | .pair a b => I.pair (a.eval I v c) (b.eval I v c)

def vb : T → Nat
  | .var i => i+1
  | .par _ => 0
  | .pair a b => max a.vb b.vb

def pb : T → Nat
  | .var _ => 0
  | .par i => i+1
  | .pair a b => max a.pb b.pb

def inst (i k : Nat) : T → T
  | .var j => if j = i then .par k else .var j
  | .par j => .par j
  | .pair a b => .pair (a.inst i k) (b.inst i k)

end T

namespace P

def eval {U : Type u} (I : Interpretation U) (v c : Nat → U) : P → Prop
  | .eq a b => a.eval I v c = b.eval I v c
  | .mem a b => I.mem (a.eval I v c) (b.eval I v c)
  | .isSet a => I.isSet (a.eval I v c)
  | .code a b => I.code (a.eval I v c) (b.eval I v c)
  | .bot => False
  | .imp a b => a.eval I v c → b.eval I v c
  | .all i a => ∀ x, a.eval I (update v i x) c

def neg (a : P) : P := .imp a .bot

def conj (a b : P) : P := (a.imp b.neg).neg

def disj (a b : P) : P := a.neg.imp b

def iff (a b : P) : P := (a.imp b).conj (b.imp a)

def ex (i : Nat) (a : P) : P := (.all i a.neg : P).neg

def vb : P → Nat
  | .eq a b | .mem a b | .code a b => max a.vb b.vb
  | .isSet a => a.vb
  | .bot => 0
  | .imp a b => max a.vb b.vb
  | .all i a => max (i+1) a.vb

def pb : P → Nat
  | .eq a b | .mem a b | .code a b => max a.pb b.pb
  | .isSet a => a.pb
  | .bot => 0
  | .imp a b => max a.pb b.pb
  | .all _ a => a.pb

def inst (i k : Nat) : P → P
  | .eq a b => .eq (a.inst i k) (b.inst i k)
  | .mem a b => .mem (a.inst i k) (b.inst i k)
  | .code a b => .code (a.inst i k) (b.inst i k)
  | .isSet a => .isSet (a.inst i k)
  | .bot => .bot
  | .imp a b => .imp (a.inst i k) (b.inst i k)
  | .all j a => if j = i then .all j a else .all j (a.inst i k)

def allMany (is : List Nat) (p : P) : P := is.foldr P.all p

def exMany (is : List Nat) (p : P) : P := is.foldr P.ex p

def close (p : P) : P := allMany (List.range p.vb) p

end P

abbrev Signed := Bool × P

abbrev Context := List Signed

def Signed.holds {U : Type u} (s : Signed) (I : Interpretation U) (v c : Nat → U) : Prop :=
  if s.1 then s.2.eval I v c else ¬ s.2.eval I v c

def Context.holds {U : Type u} (g : Context) (I : Interpretation U) (v c : Nat → U) : Prop :=
  ∀ s ∈ g, Signed.holds s I v c

def Context.fresh (g : Context) (k : Nat) : Prop := ∀ s ∈ g, s.2.pb ≤ k

inductive Equates (g : Context) : T → T → Prop where
  | hyp {a b} : (true, P.eq a b) ∈ g → Equates g a b
  | refl (a) : Equates g a a
  | symm {a b} : Equates g a b → Equates g b a
  | trans {a b c} : Equates g a b → Equates g b c → Equates g a c
  | pair {a b c d} : Equates g a c → Equates g b d → Equates g (.pair a b) (.pair c d)

inductive Refute : Context → Prop where
  | clash {g p} : (true,p) ∈ g → (false,p) ∈ g → Refute g
  | bot {g} : (true,P.bot) ∈ g → Refute g
  | eqFalse {g a b} : Equates g a b → (false,P.eq a b) ∈ g → Refute g
  | memClash {g a b c d} : Equates g a c → Equates g b d →
      (true,P.mem a b) ∈ g → (false,P.mem c d) ∈ g → Refute g
  | setClash {g a b} : Equates g a b →
      (true,P.isSet a) ∈ g → (false,P.isSet b) ∈ g → Refute g
  | codeClash {g a b c d} : Equates g a c → Equates g b d →
      (true,P.code a b) ∈ g → (false,P.code c d) ∈ g → Refute g
  | cut {g p} : Refute ((true,p)::g) → Refute ((false,p)::g) → Refute g
  | weaken {g h} : (∀ s ∈ g, s ∈ h) → Refute g → Refute h
  | impTrue {g p q} : (true,P.imp p q) ∈ g →
      Refute ((false,p)::g) → Refute ((true,q)::g) → Refute g
  | impFalse {g p q} : (false,P.imp p q) ∈ g →
      Refute ((true,p)::(false,q)::g) → Refute g
  | allTrue {g i p} (k : Nat) : (true,P.all i p) ∈ g →
      Refute ((true,p.inst i k)::g) → Refute g
  | allFalse {g i p k} : (false,P.all i p) ∈ g → Context.fresh g k →
      Refute ((false,p.inst i k)::g) → Refute g
  | nameTerm {g t k} : Context.fresh g k → t.pb ≤ k →
      Refute ((true,P.eq (.par k) t)::g) → Refute g

def Consistent (G : Signed → Prop) : Prop :=
  ∀ g : Context, (∀ s ∈ g, G s) → ¬ Refute g

def PositiveTheory (Th : P → Prop) (s : Signed) : Prop := s.1 = true ∧ Th s.2

def Con (Th : P → Prop) : Prop := Consistent (PositiveTheory Th)

open P

def fromZF : ZFFormula → P
  | .eq i j => .eq (.var i) (.var j)
  | .mem i j => .mem (.var i) (.var j)
  | .bot => .bot
  | .imp p q => .imp (fromZF p) (fromZF q)
  | .all i p => .all i (fromZF p)

def ZFCTheory (s : P) : Prop := ∃ p, ZFCode.IsAxiom p ∧ s = (fromZF p).close

def ConZFC : Prop := Con ZFCTheory

def fromTerm (f : Nat → Nat) : Term → T
  | .var i => .var (f i)
  | .pair a b => .pair (fromTerm f a) (fromTerm f b)

def fromNF (f : Nat → Nat) : Formula → P
  | .eq a b => .eq (fromTerm f a) (fromTerm f b)
  | .mem a b => .mem (fromTerm f a) (fromTerm f b)
  | .isSet a => .isSet (fromTerm f a)
  | .bot => .bot
  | .imp p q => .imp (fromNF f p) (fromNF f q)
  | .all i p => .all (f i) (fromNF f p)

namespace TargetCode

def e (a b : Nat) : P := .eq (.var a) (.var b)

def m (a b : Nat) : P := .mem (.var a) (.var b)

def s (a : Nat) : P := .isSet (.var a)

def f (a b : Nat) : P := .code (.var a) (.var b)

def pe (z a b : Nat) : P := .eq (.var z) (.pair (.var a) (.var b))

def pm (a b z : Nat) : P := .mem (.pair (.var a) (.var b)) (.var z)

def em (a b : Nat) : P := .all b (m b a).neg

def dom (a b : Nat) : P := P.ex b (f a b)

def obj (a b c : Nat) : P := (s a).conj (.all b ((m b a).imp (dom b c)))

def sub (a b c : Nat) : P := (s a).conj (.all c ((m c a).imp (m c b)))

def rep (A R e' S a : Nat) : P := .all a ((m a A).imp ((m a S).iff (pm e' a R)))

def sethood : P := allMany [0,1] ((m 0 1).imp (s 1))

def extensionality : P := allMany [0,1] ((s 0).imp ((s 1).imp
  ((.all 2 ((m 2 0).iff (m 2 1)) : P).imp (e 0 1))))

def pairInjective : P := allMany [0,1,2,3]
  (P.imp (P.eq (.pair (.var 0) (.var 1)) (.pair (.var 2) (.var 3)))
    ((e 0 2).conj (e 1 3)))

def emptyPair : P := allMany [0,1] ((em 0 2).imp ((em 1 2).imp
  (.all 2 (P.mem (.var 2) (.pair (.var 0) (.var 1))).neg)))

def f1 : P := allMany [0,1,2,3] ((f 0 1).imp ((f 2 3).imp ((e 0 2).iff (e 1 3))))

def f2 : P := allMany [0,1] ((f 0 1).imp (em 1 2))

def f3 : P := .all 0 ((s 0).imp (dom 0 1))

def f4 : P := allMany [0,1,2,3] ((f 0 1).imp ((f 2 3).imp
  (P.ex 4 (.code (.pair (.var 1) (.var 3)) (.var 4)))))

def lf : P := .all 0 ((obj 0 2 3).imp (P.ex 1 ((s 1).conj
  (.all 2 ((m 2 1).iff (exMany [3,4] ((m 3 0).conj ((f 3 4).conj (pe 2 3 4)))))))))

def prSupport : P := .all 7 ((m 7 2).imp (exMany [4,6]
  ((m 4 1).conj ((m 6 0).conj (pe 7 4 6)))))

def prUnique : P := .all 3 ((sub 3 0 6).imp (P.ex 4
  ((m 4 1).conj ((rep 0 2 4 3 6).conj
    (.all 5 ((m 5 1).imp ((rep 0 2 5 3 6).imp (e 5 4))))))))

def pr : P := .all 0 ((obj 0 6 7).imp (exMany [1,2]
  ((obj 1 6 7).conj ((s 2).conj (prSupport.conj prUnique)))))

def instanceAt (p : Formula) (i : Nat) : P :=
  .all (ZFCode.high i) ((e (ZFCode.high i) 1).imp (fromNF ZFCode.high p))

def comprehension (p : Formula) (i : Nat) : P :=
  P.ex 0 ((s 0).conj (.all 1 ((m 1 0).iff (instanceAt p i))))

def finiteTy (l : List Int) (i : Nat) : Int := (l[i]?).getD 0

def termBound : Term → Nat
  | .var i => i+1
  | .pair a b => max (termBound a) (termBound b)

def formulaBound : Formula → Nat
  | .eq a b | .mem a b => max (termBound a) (termBound b)
  | .isSet a => termBound a
  | .bot => 0
  | .imp a b => max (formulaBound a) (formulaBound b)
  | .all i p => max (i+1) (formulaBound p)

inductive IsAxiom : P → Prop where
  | sethood : IsAxiom TargetCode.sethood
  | ext : IsAxiom extensionality
  | pair : IsAxiom pairInjective
  | emptyPair : IsAxiom TargetCode.emptyPair
  | f1 : IsAxiom TargetCode.f1
  | f2 : IsAxiom TargetCode.f2
  | f3 : IsAxiom TargetCode.f3
  | f4 : IsAxiom TargetCode.f4
  | lf : IsAxiom TargetCode.lf
  | pr : IsAxiom TargetCode.pr
  | comp (p : Formula) (i : Nat) (l : List Int) (h : p.stratified (finiteTy l)) :
    IsAxiom (comprehension p i)

end TargetCode

def TargetTheory (s : P) : Prop := ∃ p, TargetCode.IsAxiom p ∧ s = p.close

def ConTarget : Prop := Con TargetTheory

end NFUTopos.Deductive

end

section

/- NFUTopos/DeductiveSyntax.lean -/
namespace NFUTopos.Deductive
universe u

/- A single recursive first-order syntax for both theories. Parameter constants
   are distinct from named bound variables. The ZFC fragment uses no pairing,
   sethood or F symbols. Parameters are auxiliary names in the proof calculus,
   not additional axioms of either theory. -/
namespace T

theorem eval_inst {U : Type u} (I : Interpretation U) (v c : Nat → U)
    (i k : Nat) (t : T) :
    (t.inst i k).eval I v c = t.eval I (update v i (c k)) c := by
  induction t with
  | var j => by_cases h : j = i <;> simp [inst,eval,update,h]
  | par j => rfl
  | pair a b ha hb => simp [inst,eval,ha,hb]

theorem eval_agree {U : Type u} (I : Interpretation U) (v w c d : Nat → U)
    (t : T) (hv : ∀ i, i < t.vb → v i = w i)
    (hc : ∀ i, i < t.pb → c i = d i) : t.eval I v c = t.eval I w d := by
  induction t with
  | var i => exact hv i (by simp [vb])
  | par i => exact hc i (by simp [pb])
  | pair a b ha hb =>
    simp only [eval]
    rw [ha (fun i hi => hv i (by simp only [vb]; omega))
      (fun i hi => hc i (by simp only [pb]; omega)),
      hb (fun i hi => hv i (by simp only [vb]; omega))
      (fun i hi => hc i (by simp only [pb]; omega))]

end T

namespace P

@[simp] theorem eval_neg {U : Type u} (I : Interpretation U) (v c : Nat → U) (p : P) :
    p.neg.eval I v c ↔ ¬ p.eval I v c := Iff.rfl
@[simp] theorem eval_conj {U : Type u} (I : Interpretation U) (v c : Nat → U) (p q : P) :
    (p.conj q).eval I v c ↔ p.eval I v c ∧ q.eval I v c := by
  classical
  change (¬ (p.eval I v c → ¬ q.eval I v c)) ↔ _
  tauto
@[simp] theorem eval_disj {U : Type u} (I : Interpretation U) (v c : Nat → U) (p q : P) :
    (p.disj q).eval I v c ↔ p.eval I v c ∨ q.eval I v c := by
  classical
  change ((¬ p.eval I v c) → q.eval I v c) ↔ _
  tauto
@[simp] theorem eval_iff {U : Type u} (I : Interpretation U) (v c : Nat → U) (p q : P) :
    (p.iff q).eval I v c ↔ (p.eval I v c ↔ q.eval I v c) := by
  rw [iff,eval_conj]; change (_ → _) ∧ (_ → _) ↔ _; tauto
@[simp] theorem eval_ex {U : Type u} (I : Interpretation U) (v c : Nat → U) (i : Nat) (p : P) :
    (p.ex i).eval I v c ↔ ∃ x, p.eval I (update v i x) c := by
  classical
  change (¬ ∀ x, ¬ p.eval I (update v i x) c) ↔ _
  exact ⟨fun h => Classical.byContradiction (fun hn => h (fun x hx => hn ⟨x,hx⟩)),
    fun ⟨x,hx⟩ h => h x hx⟩

theorem update_shadow {U : Type u} (v : Nat → U) (i : Nat) (x y : U) :
    update (update v i x) i y = update v i y := by
  funext j; by_cases h : j=i <;> simp [update,h]
theorem update_comm {U : Type u} (v : Nat → U) (i j : Nat) (x y : U) (h : i ≠ j) :
    update (update v i x) j y = update (update v j y) i x := by
  funext k; by_cases hi : k=i <;> by_cases hj : k=j <;> simp_all [update]

theorem eval_inst {U : Type u} (I : Interpretation U) (v c : Nat → U)
    (i k : Nat) (p : P) :
    (p.inst i k).eval I v c ↔ p.eval I (update v i (c k)) c := by
  induction p generalizing v with
  | eq a b => simp [inst,eval,T.eval_inst]
  | mem a b => simp [inst,eval,T.eval_inst]
  | code a b => simp [inst,eval,T.eval_inst]
  | isSet a => simp [inst,eval,T.eval_inst]
  | bot => rfl
  | imp a b ha hb => simp [inst,eval,ha,hb]
  | all j a ha =>
    by_cases h : j=i
    · subst j; simp [inst,eval,update_shadow]
    · simp only [inst,h,if_false,eval,ha]
      have h' : i ≠ j := Ne.symm h
      simp only [update_comm v j i _ _ h]

theorem eval_agree {U : Type u} (I : Interpretation U) (v w c d : Nat → U)
    (p : P) (hv : ∀ i, i < p.vb → v i = w i)
    (hc : ∀ i, i < p.pb → c i = d i) : p.eval I v c ↔ p.eval I w d := by
  induction p generalizing v w with
  | eq a b =>
    simp only [eval]; rw [a.eval_agree I v w c d (fun i hi => hv i (by simp only [vb]; omega))
      (fun i hi => hc i (by simp only [pb]; omega)), b.eval_agree I v w c d
      (fun i hi => hv i (by simp only [vb]; omega)) (fun i hi => hc i (by simp only [pb]; omega))]
  | mem a b =>
    simp only [eval]; rw [a.eval_agree I v w c d (fun i hi => hv i (by simp only [vb]; omega))
      (fun i hi => hc i (by simp only [pb]; omega)), b.eval_agree I v w c d
      (fun i hi => hv i (by simp only [vb]; omega)) (fun i hi => hc i (by simp only [pb]; omega))]
  | code a b =>
    simp only [eval]; rw [a.eval_agree I v w c d (fun i hi => hv i (by simp only [vb]; omega))
      (fun i hi => hc i (by simp only [pb]; omega)), b.eval_agree I v w c d
      (fun i hi => hv i (by simp only [vb]; omega)) (fun i hi => hc i (by simp only [pb]; omega))]
  | isSet a => simp only [eval]; rw [a.eval_agree I v w c d hv hc]
  | bot => rfl
  | imp a b ha hb =>
    simp only [eval,ha v w (fun i hi => hv i (by simp only [vb]; omega))
      (fun i hi => hc i (by simp only [pb]; omega)), hb v w
      (fun i hi => hv i (by simp only [vb]; omega)) (fun i hi => hc i (by simp only [pb]; omega))]
  | all j a ha =>
    simp only [eval]
    apply forall_congr'
    intro x
    apply ha
    · intro i hi; by_cases h : i=j
      · simp [update,h]
      · simp only [update,h,if_false]; exact hv i (by simp only [vb]; omega)
    · exact hc

/- Universal closure is equivalent to truth under every original assignment. -/
theorem allMany_of_all {U : Type u} (I : Interpretation U) (c : Nat → U)
    (is : List Nat) (p : P) (h : ∀ v, p.eval I v c) (v : Nat → U) :
    (allMany is p).eval I v c := by
  induction is generalizing v with
  | nil => exact h v
  | cons i is ih => exact fun x => ih (update v i x)

theorem specialize_exact {U : Type u} (I : Interpretation U) (c : Nat → U)
    (is : List Nat) (p : P) (v w : Nat → U)
    (h : (allMany is p).eval I v c) :
    p.eval I (fun i => if i ∈ is then w i else v i) c := by
  induction is generalizing v with
  | nil => simpa [allMany] using h
  | cons i is ih =>
    have hh := ih (update v i (w i)) (h (w i))
    have he : (fun k => if k ∈ is then w k else update v i (w i) k) =
        (fun k => if k ∈ i :: is then w k else v k) := by
      funext k
      by_cases hk : k ∈ is <;> by_cases e : k = i <;> simp_all [update]
    rw [he] at hh
    exact hh

theorem eval_close {U : Type u} (I : Interpretation U) (c v : Nat → U) (p : P) :
    p.close.eval I v c ↔ ∀ w, p.eval I w c := by
  constructor
  · intro h w
    have hh := specialize_exact I c (List.range p.vb) p v w h
    apply (p.eval_agree I _ w c c (fun i hi => by simp [List.mem_range,hi])
      (fun _ _ => rfl)).mp hh
  · intro h; exact allMany_of_all I c _ p h v

end P
end NFUTopos.Deductive

end

section

/- NFUTopos/Tableau.lean -/
namespace NFUTopos.Deductive
universe u

/- Finite equational derivations. No semantic validity rule is used. -/
theorem Equates.sound {U : Type u} {I : Interpretation U} {v c : Nat → U}
    {g : Context} {a b : T} (h : Equates g a b) (hg : g.holds I v c) :
    a.eval I v c = b.eval I v c := by
  induction h with
  | hyp h => exact hg _ h
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | pair _ _ ih₁ ih₂ => simp only [T.eval,ih₁,ih₂]

/- A finitary classical signed tableau calculus with equality, cut and
    eigenparameter rules. Positive universal instances use named parameters;
    the nameTerm rule supplies names for arbitrary terms. All rules are
    purely syntactic (including the fresh-name condition). -/
theorem Context.holds_cons {U : Type u} (I : Interpretation U) (v c : Nat → U)
    {g : Context} {s : Signed} (hs : s.holds I v c) (hg : g.holds I v c) :
    Context.holds (s::g) I v c := by
  intro t ht
  rcases List.mem_cons.mp ht with h|h
  · subst t; exact hs
  · exact hg t h

theorem Context.holds_fresh {U : Type u} (I : Interpretation U) (v c : Nat → U)
    {g : Context} {k : Nat} (hf : g.fresh k) (x : U) (hg : g.holds I v c) :
    g.holds I v (update c k x) := by
  intro s hs
  have he := s.2.eval_agree I v v c (update c k x) (fun _ _ => rfl)
    (fun j hj => by
      have hjk := hf s hs
      have hn : j ≠ k := by omega
      simp [update,hn])
  have hh := hg s hs
  rcases s with ⟨b,p⟩
  cases b <;> simp_all [Signed.holds]

/- Soundness, by induction on a finite syntactic refutation. -/
theorem Refute.sound {U : Type u} (I : Interpretation U) (v c : Nat → U)
    {g : Context} (h : Refute g) : ¬ g.holds I v c := by
  classical
  induction h generalizing c with
  | clash ht hf => exact fun hg => (hg _ hf) (hg _ ht)
  | bot ht => exact fun hg => hg _ ht
  | eqFalse he hf => exact fun hg => (hg _ hf) (he.sound hg)
  | memClash he₁ he₂ ht hf =>
    intro hg; apply hg _ hf; change I.mem _ _
    rw [← he₁.sound hg, ← he₂.sound hg]; exact hg _ ht
  | setClash he ht hf =>
    intro hg; apply hg _ hf; change I.isSet _
    rw [← he.sound hg]; exact hg _ ht
  | codeClash he₁ he₂ ht hf =>
    intro hg; apply hg _ hf; change I.code _ _
    rw [← he₁.sound hg, ← he₂.sound hg]; exact hg _ ht
  | @cut g p _ _ ht hf =>
    intro hg; by_cases hp : p.eval I v c
    · exact ht c (Context.holds_cons I v c (s := (true,p)) hp hg)
    · exact hf c (Context.holds_cons I v c (s := (false,p)) hp hg)
  | weaken hs _ ih => exact fun hg => ih c (fun s hm => hg s (hs s hm))
  | @impTrue g p q hm _ _ h₁ h₂ =>
    intro hg; have hi : p.eval I v c → q.eval I v c := hg _ hm
    by_cases hp : p.eval I v c
    · exact h₂ c (Context.holds_cons I v c (s := (true,q)) (hi hp) hg)
    · exact h₁ c (Context.holds_cons I v c (s := (false,p)) hp hg)
  | @impFalse g p q hm _ ih =>
    intro hg; have hn : ¬ (p.eval I v c → q.eval I v c) := hg _ hm
    have hp : p.eval I v c := Classical.byContradiction (fun h => hn (fun h' => False.elim (h h')))
    have hq : ¬ q.eval I v c := fun h => hn (fun _ => h)
    exact ih c (Context.holds_cons I v c (s := (true,p)) hp (Context.holds_cons I v c (s := (false,q)) hq hg))
  | @allTrue g i p k hm _ ih =>
    intro hg; have hp : ∀ x, p.eval I (update v i x) c := hg _ hm
    exact ih c (Context.holds_cons I v c (s := (true,p.inst i k)) ((p.eval_inst I v c i k).mpr (hp (c k))) hg)
  | @allFalse g i p k hm hf _ ih =>
    intro hg
    have hn : ¬ ∀ x, p.eval I (update v i x) c := hg _ hm
    obtain ⟨x,hx⟩ : ∃ x, ¬ p.eval I (update v i x) c := by
      by_contra h; exact hn (fun x => Classical.byContradiction (fun hx => h ⟨x,hx⟩))
    let d := update c k x
    have hpb : p.pb ≤ k := hf _ hm
    have he := p.eval_agree I (update v i x) (update v i x) c d (fun _ _ => rfl)
      (fun j hj => by
        have hjk : j ≠ k := by omega
        simp [d,update,hjk])
    have hdx : d k = x := by simp [d,update]
    have hinst : ¬ (p.inst i k).eval I v d := by
      intro h; have hh := (p.eval_inst I v d i k).mp h
      rw [hdx] at hh; exact hx (he.mpr hh)
    exact ih d (Context.holds_cons I v d (s := (false,p.inst i k)) hinst (Context.holds_fresh I v c hf x hg))
  | @nameTerm g t k hf ht _ ih =>
    intro hg
    let x := t.eval I v c
    let d := update c k x
    have he := t.eval_agree I v v c d (fun _ _ => rfl)
      (fun j hj => by
        have hn : j ≠ k := by omega
        simp [d,update,hn])
    have hname : (P.eq (.par k) t).eval I v d := by
      change d k = t.eval I v d
      simpa [d,update,x] using he
    exact ih d (Context.holds_cons I v d (s := (true,P.eq (.par k) t)) hname (Context.holds_fresh I v c hf x hg))

/- A syntactic consistency statement: no finite signed subcontext of the
    theory has a tableau refutation. No quantification over models. -/
theorem consistent_of_model {U : Type u} (I : Interpretation U) (v c : Nat → U)
    {G : Signed → Prop} (h : ∀ s, G s → s.holds I v c) : Consistent G := by
  intro g hg hr; exact hr.sound I v c (fun s hs => h s (hg s hs))

end NFUTopos.Deductive

end

section

/- NFUTopos/DeductiveEncoding.lean -/
namespace NFUTopos.Deductive
universe u
open P

/- Embed the actual frozen pure membership syntax. -/
@[simp] theorem eval_fromZF {U : Type u} (I : Interpretation U) (v c : Nat → U)
    (p : ZFFormula) : (fromZF p).eval I v c ↔ p.eval I.mem v := by
  induction p generalizing v with
  | eq i j => rfl
  | mem i j => rfl
  | bot => rfl
  | imp p q hp hq => simp [fromZF,P.eval,ZFFormula.eval,hp,hq]
  | all i p hp => simp [fromZF,P.eval,ZFFormula.eval,hp]

@[simp] theorem fromZF_pb (p : ZFFormula) : (fromZF p).pb = 0 := by
  induction p <;> simp_all [fromZF,P.pb,T.pb]
/- ZFC axioms are precisely the universal closures of the previously proved
    ZFCode encoding. No F-symbol or pairing symbol occurs. -/
theorem zfcTheory_pb {s : P} (h : ZFCTheory s) : s.pb = 0 := by
  obtain ⟨p,hp,rfl⟩ := h
  have aux (is : List Nat) : (P.allMany is (fromZF p)).pb = 0 := by
    induction is <;> simp_all [P.allMany,P.pb]
  exact aux _

theorem zfcTheory_iff {U : Type u} (I : Interpretation U) (v c : Nat → U)
    (hn : Nonempty U) : (∀ s, ZFCTheory s → s.eval I v c) ↔ ZFCAxioms I.mem := by
  constructor
  · intro h
    apply ZFCode.axioms_of_models hn
    intro p hp w
    exact (eval_fromZF I w c p).mp ((P.eval_close I c v _).mp (h _ ⟨p,hp,rfl⟩) w)
  · intro h s hs
    obtain ⟨p,hp,rfl⟩ := hs
    apply (P.eval_close I c v _).mpr
    intro w
    exact (eval_fromZF I w c p).mpr (ZFCode.models_of_axioms h p hp w)

/- Encode the ordinary NFU fragment, with capture-free uniform renaming. -/
@[simp] theorem eval_fromTerm {U : Type u} (N : Expansion U) (v c : Nat → U)
    (f : Nat → Nat) (t : Term) :
    (fromTerm f t).eval (Interpretation.ofExpansion N) v c = t.eval N.toSignature (v ∘ f) := by
  induction t <;> simp_all [fromTerm,T.eval,Term.eval,Interpretation.ofExpansion,Function.comp_def]

@[simp] theorem eval_fromNF {U : Type u} (N : Expansion U) (v c : Nat → U)
    (f : Nat → Nat) (hf : Function.Injective f) (p : Formula) :
    (fromNF f p).eval (Interpretation.ofExpansion N) v c ↔ p.eval N.toSignature (v ∘ f) := by
  induction p generalizing v with
  | eq a b => simp [fromNF,P.eval,Formula.eval]
  | mem a b =>
    change N.mem ((fromTerm f a).eval (Interpretation.ofExpansion N) v c)
      ((fromTerm f b).eval (Interpretation.ofExpansion N) v c) ↔ _
    rw [eval_fromTerm, eval_fromTerm]
    rfl
  | isSet a =>
    change N.isSet ((fromTerm f a).eval (Interpretation.ofExpansion N) v c) ↔ _
    rw [eval_fromTerm]
    rfl
  | bot => rfl
  | imp p q hp hq => simp [fromNF,P.eval,Formula.eval,hp,hq]
  | all i p hp =>
    have he (x : U) : update v (f i) x ∘ f = update (v ∘ f) i x := by
      funext j; by_cases h : j=i
      · subst j; simp [update]
      · have h' : f j ≠ f i := fun e => h (hf e)
        simp [Function.comp_def,update,h,h']
    simp only [fromNF,P.eval,Formula.eval,hp,he]

namespace TargetCode

-- Small constructors used only for the explicit object-language templates.
/- Exact PR including the graph-support conjunct from Specification.lean.
    A=0, E=1, R=2, S=3, e=4, e'=5, a=6, graph member z=7. -/
/- Fresh low names are 0 (the comprehension witness) and 1 (test member).
    All original names, including binders, are moved above them. -/
-- A finite stratification certificate. No unbounded type assignment is
-- part of a tableau proof or of the syntactic axiom certificate.
theorem level_agree (t s : Nat → Int) (a : Term)
    (h : ∀ i, i < termBound a → t i = s i) : a.level t = a.level s := by
  induction a with
  | var i => exact h i (by simp [termBound])
  | pair a b ha hb => exact ha (fun i hi => h i (by simp only [termBound]; omega))

theorem typed_agree (t s : Nat → Int) (a : Term)
    (h : ∀ i, i < termBound a → t i = s i) : a.wellTyped t ↔ a.wellTyped s := by
  induction a with
  | var i => rfl
  | pair a b ha hb =>
    have h₁ : ∀ i, i < termBound a → t i = s i := fun i hi => h i (by simp only [termBound]; omega)
    have h₂ : ∀ i, i < termBound b → t i = s i := fun i hi => h i (by simp only [termBound]; omega)
    simp only [Term.wellTyped,ha h₁,hb h₂,level_agree t s a h₁,level_agree t s b h₂]

theorem strat_agree (t s : Nat → Int) (p : Formula)
    (h : ∀ i, i < formulaBound p → t i = s i) : p.stratified t ↔ p.stratified s := by
  induction p with
  | eq a b =>
    have h₁ : ∀ i, i < termBound a → t i = s i := fun i hi => h i (by simp only [formulaBound]; omega)
    have h₂ : ∀ i, i < termBound b → t i = s i := fun i hi => h i (by simp only [formulaBound]; omega)
    simp only [Formula.stratified,typed_agree t s a h₁,typed_agree t s b h₂,
      level_agree t s a h₁,level_agree t s b h₂]
  | mem a b =>
    have h₁ : ∀ i, i < termBound a → t i = s i := fun i hi => h i (by simp only [formulaBound]; omega)
    have h₂ : ∀ i, i < termBound b → t i = s i := fun i hi => h i (by simp only [formulaBound]; omega)
    simp only [Formula.stratified,typed_agree t s a h₁,typed_agree t s b h₂,
      level_agree t s a h₁,level_agree t s b h₂]
  | isSet a => exact typed_agree t s a h
  | bot => rfl
  | imp a b ha hb =>
    simp only [Formula.stratified,ha (fun i hi => h i (by simp only [formulaBound]; omega)),
      hb (fun i hi => h i (by simp only [formulaBound]; omega))]
  | all i p hp => exact hp (fun j hj => h j (by simp only [formulaBound]; omega))

theorem finite_certificate (p : Formula) (t : Nat → Int) (ht : p.stratified t) :
    ∃ l : List Int, p.stratified (finiteTy l) := by
  let l := (List.range (formulaBound p)).map t
  refine ⟨l,(strat_agree t (finiteTy l) p ?_).mp ht⟩
  intro i hi
  simp [finiteTy,l,List.getElem?_map,List.getElem?_range,hi]

-- The following local simp rules evaluate only formula constructors, not
-- the arbitrary stratified formula inside a comprehension instance.
@[simp] theorem eval_e {U : Type u} (I : Interpretation U) (v c : Nat → U) (a b : Nat) :
    (e a b).eval I v c ↔ v a = v b := Iff.rfl
@[simp] theorem eval_m {U : Type u} (I : Interpretation U) (v c : Nat → U) (a b : Nat) :
    (m a b).eval I v c ↔ I.mem (v a) (v b) := Iff.rfl
@[simp] theorem eval_s {U : Type u} (I : Interpretation U) (v c : Nat → U) (a : Nat) :
    (s a).eval I v c ↔ I.isSet (v a) := Iff.rfl
@[simp] theorem eval_f {U : Type u} (I : Interpretation U) (v c : Nat → U) (a b : Nat) :
    (f a b).eval I v c ↔ I.code (v a) (v b) := Iff.rfl
@[simp] theorem eval_all {U : Type u} (I : Interpretation U) (v c : Nat → U) (i : Nat) (p : P) :
    (P.all i p).eval I v c ↔ ∀ x, p.eval I (update v i x) c := Iff.rfl
@[simp] theorem eval_imp {U : Type u} (I : Interpretation U) (v c : Nat → U) (p q : P) :
    (P.imp p q).eval I v c ↔ (p.eval I v c → q.eval I v c) := Iff.rfl

@[simp] theorem eval_instanceAt {U : Type u} (N : Expansion U) (v c : Nat → U)
    (p : Formula) (i : Nat) :
    (instanceAt p i).eval (Interpretation.ofExpansion N) v c ↔
      p.eval N.toSignature (update (ZFCode.params v) i (v 1)) := by
  have he (x : U) : update v (ZFCode.high i) x ∘ ZFCode.high =
      update (ZFCode.params v) i x := ZFCode.params_high_update v i x
  have hn : 1 ≠ ZFCode.high i := by simp [ZFCode.high]
  simp only [instanceAt,eval_all,eval_imp,eval_e,eval_fromNF _ _ _ _ ZFCode.high_inj,he,
    ZFCode.update_at,ZFCode.update_off _ _ _ _ hn]
  exact ⟨fun h => h (v 1) rfl, fun h x hx => hx.symm ▸ h⟩

/- Every frozen NFU+F axiom gives its syntactic counterpart, including all
    stratified comprehension instances. -/
theorem models_of_axioms {U : Type u} {N : Expansion U} (h : N.Axioms)
    (p : P) (hp : IsAxiom p) (v c : Nat → U) : p.eval (Interpretation.ofExpansion N) v c := by
  classical
  cases hp with
  | sethood => simpa [sethood,allMany,Interpretation.ofExpansion,update] using h.base.sethood
  | ext => simpa [extensionality,allMany,Interpretation.ofExpansion,update] using h.base.extensionality
  | pair => simpa [pairInjective,allMany,P.eval,T.eval,Interpretation.ofExpansion,update] using h.base.pair_injective
  | emptyPair => simpa [emptyPair,em,allMany,Empty,P.eval,T.eval,Interpretation.ofExpansion,update] using h.base.empty_pair
  | f1 => simpa [TargetCode.f1,allMany,Expansion.F1,Interpretation.ofExpansion,update] using h.f1
  | f2 => simpa [TargetCode.f2,em,allMany,Expansion.F2,Empty,Interpretation.ofExpansion,update] using h.f2
  | f3 => simpa [TargetCode.f3,dom,Expansion.F3,Expansion.domain,Interpretation.ofExpansion,update] using h.f3
  | f4 => simpa [TargetCode.f4,allMany,Expansion.F4,Expansion.domain,P.eval,T.eval,Interpretation.ofExpansion,update] using h.f4
  | lf => simpa [TargetCode.lf,obj,dom,pe,exMany,Expansion.LF,Expansion.object,Expansion.domain,
      P.eval,T.eval,Interpretation.ofExpansion,update] using h.lf
  | pr => simpa [TargetCode.pr,prSupport,prUnique,obj,dom,pe,pm,sub,rep,exMany,Expansion.PR,Expansion.object,
      Expansion.domain,Expansion.represents,Subset,P.eval,T.eval,Interpretation.ofExpansion,update] using h.pr
  | comp p i l ht =>
    simp [comprehension,ZFCode.update_at,ZFCode.update_off,ZFCode.params_low_update]
    exact h.base.comprehension p (finiteTy l) (ZFCode.params v) i ht

/- The converse is needed for a faithful, not merely sound, encoding. -/
theorem axioms_of_models {U : Type u} {N : Expansion U} (hn : Nonempty U)
    (c : Nat → U)
    (h : ∀ p, IsAxiom p → ∀ v : Nat → U, p.eval (Interpretation.ofExpansion N) v c) : N.Axioms := by
  classical
  let v : Nat → U := fun _ => Classical.choice hn
  refine ⟨⟨hn,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · simpa [sethood,allMany,Interpretation.ofExpansion,update] using h _ .sethood v
  · simpa [extensionality,allMany,Interpretation.ofExpansion,update] using h _ .ext v
  · simpa [pairInjective,allMany,P.eval,T.eval,Interpretation.ofExpansion,update] using h _ .pair v
  · intro p t w i ht
    obtain ⟨l,hl⟩ := finite_certificate p t ht
    have hh := h _ (.comp p i l hl) (ZFCode.extend w)
    simp [comprehension,ZFCode.update_at,ZFCode.update_off,ZFCode.params_low_update] at hh
    exact hh
  · simpa [emptyPair,em,allMany,Empty,P.eval,T.eval,Interpretation.ofExpansion,update] using h _ .emptyPair v
  · simpa [TargetCode.f1,allMany,Expansion.F1,Interpretation.ofExpansion,update] using h _ .f1 v
  · simpa [TargetCode.f2,em,allMany,Expansion.F2,Empty,Interpretation.ofExpansion,update] using h _ .f2 v
  · simpa [TargetCode.f3,dom,Expansion.F3,Expansion.domain,Interpretation.ofExpansion,update] using h _ .f3 v
  · simpa [TargetCode.f4,allMany,Expansion.F4,Expansion.domain,P.eval,T.eval,Interpretation.ofExpansion,update] using h _ .f4 v
  · simpa [TargetCode.lf,obj,dom,pe,exMany,Expansion.LF,Expansion.object,Expansion.domain,
      P.eval,T.eval,Interpretation.ofExpansion,update] using h _ .lf v
  · simpa [TargetCode.pr,prSupport,prUnique,obj,dom,pe,pm,sub,rep,exMany,Expansion.PR,
      Expansion.object,Expansion.domain,Expansion.represents,Subset,P.eval,T.eval,
      Interpretation.ofExpansion,update] using h _ .pr v


end TargetCode

theorem conTarget_of_axioms {U : Type u} {N : Expansion U} (h : N.Axioms) : ConTarget := by
  classical
  let v : Nat → U := fun _ => Classical.choice h.base.nonempty
  apply consistent_of_model (Interpretation.ofExpansion N) v v
  intro s hs
  obtain ⟨b,p⟩ := s
  obtain ⟨hb,q,hq,he⟩ := hs
  change b = true at hb
  change p = q.close at he
  subst b; subst p
  exact (P.eval_close _ _ _ _).mpr (fun w => TargetCode.models_of_axioms h q hq w v)

/-- Parameter-freeness of the ordinary NFU syntax. -/
@[simp] theorem fromTerm_pb (f : Nat → Nat) (a : Term) : (fromTerm f a).pb = 0 := by
  induction a <;> simp_all [fromTerm,T.pb]
@[simp] theorem fromNF_pb (f : Nat → Nat) (p : Formula) : (fromNF f p).pb = 0 := by
  induction p <;> simp_all [fromNF,P.pb]

theorem TargetCode.axiom_pb {p : P} (h : TargetCode.IsAxiom p) : p.pb = 0 := by
  cases h <;> simp [TargetCode.sethood,TargetCode.extensionality,TargetCode.pairInjective,
    TargetCode.emptyPair,TargetCode.f1,TargetCode.f2,TargetCode.f3,TargetCode.f4,
    TargetCode.lf,TargetCode.pr,TargetCode.prSupport,TargetCode.prUnique,
    TargetCode.comprehension,TargetCode.instanceAt,TargetCode.e,TargetCode.m,TargetCode.s,
    TargetCode.f,TargetCode.pe,TargetCode.pm,TargetCode.em,TargetCode.dom,TargetCode.obj,
    TargetCode.sub,TargetCode.rep,P.allMany,P.exMany,P.ex,P.iff,P.conj,P.neg,P.pb,T.pb]

theorem targetTheory_pb {s : P} (h : TargetTheory s) : s.pb = 0 := by
  obtain ⟨p,hp,rfl⟩ := h
  have aux (is : List Nat) : (P.allMany is p).pb = 0 := by
    induction is <;> simp_all [P.allMany,P.pb,TargetCode.axiom_pb hp]
  exact aux _

theorem targetTheory_iff {U : Type u} (N : Expansion U) (v c : Nat → U) (hn : Nonempty U) :
    (∀ p, TargetTheory p → p.eval (Interpretation.ofExpansion N) v c) ↔ N.Axioms := by
  constructor
  · intro h
    apply TargetCode.axioms_of_models hn c
    intro p hp w
    exact (P.eval_close _ c v p).mp (h _ ⟨p,hp,rfl⟩) w
  · intro h p hp
    obtain ⟨q,hq,rfl⟩ := hp
    exact (P.eval_close _ c v q).mpr (fun w => TargetCode.models_of_axioms h q hq w c)

theorem conZFC_of_model (h : HasZFCModel) : ConZFC := by
  obtain ⟨U,m,hm⟩ := h
  let I := Interpretation.ofZF m
  let v : Nat → U := fun _ => Classical.choice hm.nonempty
  have hs := (zfcTheory_iff I v v hm.nonempty).mpr hm
  apply consistent_of_model I v v
  intro s hh
  obtain ⟨b,p⟩ := s
  obtain ⟨hb,hp⟩ := hh
  change b = true at hb
  subst b
  exact hs p hp


end NFUTopos.Deductive

end

section

/- NFUTopos/HenkinSaturation.lean -/
namespace NFUTopos.Deductive

/- Countable Henkin construction for the explicit finitary calculus.
   All added assumptions are finite at each stage; the original theory
   is parameter-free. This is what makes eigenparameter choices legitimate. -/
def Extend (G : Signed → Prop) (s : Signed) (t : Signed) : Prop := t = s ∨ G t

def WithExtras (G : Signed → Prop) (l : Context) (s : Signed) : Prop := G s ∨ s ∈ l

theorem extend_mono {G H : Signed → Prop} (h : ∀ s, G s → H s) (a : Signed) :
    ∀ s, Extend G a s → Extend H a s := by
  intro s hs; exact hs.elim Or.inl (fun hh => Or.inr (h s hh))

theorem Consistent.mono {G H : Signed → Prop} (h : Consistent H) (hg : ∀ s, G s → H s) :
    Consistent G := fun l hl => h l (fun s hs => hg s (hl s hs))

theorem notConsistent {G : Signed → Prop} (h : ¬ Consistent G) :
    ∃ l : Context, (∀ s ∈ l, G s) ∧ Refute l := by
  classical
  by_contra hn
  apply h
  intro l hl hr
  exact hn ⟨l,hl,hr⟩

theorem extend_decide {G : Signed → Prop} (h : Consistent G) (p : P) :
    Consistent (Extend G (true,p)) ∨ Consistent (Extend G (false,p)) := by
  classical
  by_cases ht : Consistent (Extend G (true,p))
  · exact Or.inl ht
  · right
    by_contra hf
    obtain ⟨l,hl,hr⟩ := notConsistent ht
    obtain ⟨r,hr',hs⟩ := notConsistent hf
    let g : Context := l.filter (fun s => decide (s ≠ (true,p))) ++ r.filter (fun s => decide (s ≠ (false,p)))
    have hg : ∀ s ∈ g, G s := by
      intro s hmem
      rcases List.mem_append.mp hmem with hmem|hmem
      · have hh := List.mem_filter.mp hmem
        exact (hl s hh.1).resolve_left (by simpa using hh.2)
      · have hh := List.mem_filter.mp hmem
        exact (hr' s hh.1).resolve_left (by simpa using hh.2)
    apply h g hg
    apply Refute.cut (p := p)
    · apply Refute.weaken _ hr
      intro s hmem; by_cases he : s = (true,p)
      · simp [he]
      · apply List.mem_cons.mpr; right
        exact List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨hmem,by simp [he]⟩))
    · apply Refute.weaken _ hs
      intro s hmem; by_cases he : s = (false,p)
      · simp [he]
      · apply List.mem_cons.mpr; right
        exact List.mem_append.mpr (Or.inr (List.mem_filter.mpr ⟨hmem,by simp [he]⟩))

-- Explicit finite bounds, using only the external natural numbers.
def contextBound : Context → Nat
  | [] => 0
  | s::l => max s.2.pb (contextBound l)

theorem contextBound_le {l : Context} {s : Signed} (h : s ∈ l) : s.2.pb ≤ contextBound l := by
  induction l with
  | nil => simp at h
  | cons t l ih =>
    rcases List.mem_cons.mp h with h|h
    · subst t; exact Nat.le_max_left _ _
    · exact (ih h).trans (Nat.le_max_right _ _)

theorem withExtras_bound {G : Signed → Prop} (hG : ∀ s, G s → s.2.pb = 0)
    (l : Context) {s : Signed} (hs : WithExtras G l s) : s.2.pb ≤ contextBound l := by
  rcases hs with h|h
  · rw [hG s h]; exact Nat.zero_le _
  · exact contextBound_le h

theorem extend_witness {G : Signed → Prop} (h : Consistent G) {i k : Nat} {p : P}
    (ha : G (false,P.all i p)) (hf : ∀ s, G s → s.2.pb ≤ k) :
    Consistent (Extend G (false,p.inst i k)) := by
  classical
  intro l hl hr
  let s : Signed := (false,p.inst i k)
  let g : Context := (false,P.all i p) :: l.filter (fun t => decide (t ≠ s))
  have hg : ∀ t ∈ g, G t := by
    intro t ht
    rcases List.mem_cons.mp ht with ht|ht
    · simpa [ht] using ha
    · have hh := List.mem_filter.mp ht
      exact (hl t hh.1).resolve_left (by simpa [s] using hh.2)
  apply h g hg
  apply Refute.allFalse (i:=i) (p:=p) (k:=k)
  · simp [g]
  · exact fun t ht => hf t (hg t ht)
  · apply Refute.weaken _ hr
    intro t ht; by_cases e : t = s
    · simp [e,s]
    · apply List.mem_cons.mpr; right
      exact List.mem_cons.mpr (Or.inr (List.mem_filter.mpr ⟨ht,by simp [e]⟩))

theorem extend_name {G : Signed → Prop} (h : Consistent G) (t : T) (k : Nat)
    (hf : ∀ s, G s → s.2.pb ≤ k) (ht : t.pb ≤ k) :
    Consistent (Extend G (true,P.eq (.par k) t)) := by
  classical
  intro l hl hr
  let s : Signed := (true,P.eq (.par k) t)
  let g : Context := l.filter (fun t => decide (t ≠ s))
  have hg : ∀ u ∈ g, G u := by
    intro u hu
    have hh := List.mem_filter.mp hu
    exact (hl u hh.1).resolve_left (by simpa [s] using hh.2)
  apply h g hg
  apply Refute.nameTerm (t:=t) (k:=k) (fun u hu => hf u (hg u hu)) ht
  apply Refute.weaken _ hr
  intro u hu; by_cases e : u = s
  · simp [e,s]
  · exact List.mem_cons.mpr (Or.inr (List.mem_filter.mpr ⟨hu,by simp [e]⟩))

theorem consistent_cons {G : Signed → Prop} {l : Context} {s : Signed}
    (h : Consistent (Extend (WithExtras G l) s)) : Consistent (WithExtras G (s::l)) := by
  apply h.mono
  intro u hu
  rcases hu with hu|hu
  · exact Or.inr (Or.inl hu)
  · rcases List.mem_cons.mp hu with hu|hu
    · exact Or.inl hu
    · exact Or.inr (Or.inr hu)

noncomputable def decideSign (G : Signed → Prop) (p : P) : Bool := by
  classical
  exact if Consistent (Extend G (true,p)) then true else false

theorem decideSign_consistent {G : Signed → Prop} (h : Consistent G) (p : P) :
    Consistent (Extend G (decideSign G p,p)) := by
  classical
  rcases extend_decide h p with ht|hf
  · simpa [decideSign,ht] using ht
  · by_cases ht : Consistent (Extend G (true,p))
    · simpa [decideSign,ht] using ht
    · simpa [decideSign,ht] using hf

noncomputable def decideList (G : Signed → Prop) (l : Context) (p : P) : Context :=
  (decideSign (WithExtras G l) p,p)::l

/-- A negative universal is immediately supplied a fresh counterexample. -/
def witnessList (b : Bool) (p : P) (l : Context) : Context :=
  match b,p with
  | false,.all i q => (false,q.inst i (contextBound l))::l
  | _,_ => l

theorem witnessList_consistent {G : Signed → Prop} (hG : ∀ s, G s → s.2.pb = 0)
    (l : Context) (p : P) (b : Bool) (h : Consistent (WithExtras G ((b,p)::l))) :
    Consistent (WithExtras G (witnessList b p ((b,p)::l))) := by
  cases b <;> cases p <;> try exact h
  apply consistent_cons
  apply extend_witness h
  · exact Or.inr (by simp)
  · exact fun s hs => withExtras_bound hG _ hs

def nameList (l : Context) (t : T) : Context :=
  (true,P.eq (.par (max (contextBound l) t.pb)) t)::l

theorem nameList_consistent {G : Signed → Prop} (hG : ∀ s, G s → s.2.pb = 0)
    (l : Context) (t : T) (h : Consistent (WithExtras G l)) :
    Consistent (WithExtras G (nameList l t)) := by
  apply consistent_cons
  apply extend_name h
  · exact fun s hs => (withExtras_bound hG _ hs).trans (Nat.le_max_left _ _)
  · exact Nat.le_max_right _ _

-- Encodable is the syntactic enumeration, not an enumeration of models.
def enumP (n : Nat) : P := (Encodable.decode (α := P) n).getD .bot
def enumT (n : Nat) : T := (Encodable.decode (α := T) n).getD (.par 0)
@[simp] theorem enumP_encode (p : P) : enumP (Encodable.encode p) = p := by simp [enumP]
@[simp] theorem enumT_encode (t : T) : enumT (Encodable.encode t) = t := by simp [enumT]

noncomputable def stages (G : Signed → Prop) : Nat → Context
  | 0 => []
  | n+1 =>
    let l := stages G n
    let p := enumP n
    let b := decideSign (WithExtras G l) p
    nameList (witnessList b p ((b,p)::l)) (enumT n)

theorem stages_consistent {G : Signed → Prop} (hG : ∀ s, G s → s.2.pb = 0)
    (h : Consistent G) (n : Nat) : Consistent (WithExtras G (stages G n)) := by
  induction n with
  | zero => exact h.mono (fun s hs => hs.resolve_right (by simp [stages]))
  | succ n ih =>
    unfold stages
    apply nameList_consistent hG
    apply witnessList_consistent hG
    exact consistent_cons (decideSign_consistent ih _)

theorem witnessList_mono (b : Bool) (p : P) (l : Context) :
    ∀ s ∈ l, s ∈ witnessList b p l := by
  intro s hs; cases b <;> cases p <;> simp [witnessList,hs]

theorem stages_step (G : Signed → Prop) (n : Nat) : ∀ s ∈ stages G n, s ∈ stages G (n+1) := by
  intro s hs
  unfold stages
  apply List.mem_cons.mpr; right
  apply witnessList_mono
  exact List.mem_cons.mpr (Or.inr hs)

theorem stages_mono (G : Signed → Prop) {n m : Nat} (h : n ≤ m) :
    ∀ s ∈ stages G n, s ∈ stages G m := by
  induction h with
  | refl => exact fun _ h => h
  | step h ih => exact fun s hs => stages_step G _ s (ih s hs)

def Saturated (G : Signed → Prop) (s : Signed) : Prop := G s ∨ ∃ n, s ∈ stages G n

theorem finite_bound {G : Signed → Prop} (l : Context) (h : ∀ s ∈ l, Saturated G s) :
    ∃ n, ∀ s ∈ l, WithExtras G (stages G n) s := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons s l ih =>
    obtain ⟨n,hn⟩ := ih (fun t ht => h t (List.mem_cons.mpr (Or.inr ht)))
    rcases h s (by simp) with hs|⟨m,hm⟩
    · exact ⟨n,fun t ht => (List.mem_cons.mp ht).elim (fun e => Or.inl (e.symm ▸ hs)) (hn t)⟩
    · refine ⟨max n m,?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with ht|ht
      · subst t; exact Or.inr (stages_mono G (Nat.le_max_right _ _) s hm)
      · exact (hn t ht).elim Or.inl (fun hh => Or.inr (stages_mono G (Nat.le_max_left _ _) t hh))

theorem saturated_consistent {G : Signed → Prop} (hG : ∀ s, G s → s.2.pb = 0)
    (h : Consistent G) : Consistent (Saturated G) := by
  intro l hl hr
  obtain ⟨n,hn⟩ := finite_bound l hl
  exact stages_consistent hG h n l hn hr

theorem saturation_decides (G : Signed → Prop) (p : P) :
    Saturated G (true,p) ∨ Saturated G (false,p) := by
  let n := Encodable.encode p
  let l := stages G n
  let b := decideSign (WithExtras G l) p
  have hm : (b,p) ∈ stages G (n+1) := by
    unfold stages
    simp only [n,enumP_encode]
    apply List.mem_cons.mpr; right
    apply witnessList_mono
    simp [b,l,n]
  cases hb : b with
  | false => exact Or.inr (Or.inr ⟨n+1,hb ▸ hm⟩)
  | true => exact Or.inl (Or.inr ⟨n+1,hb ▸ hm⟩)

theorem saturation_names (G : Signed → Prop) (t : T) :
    ∃ k, Saturated G (true,P.eq (.par k) t) := by
  let n := Encodable.encode t
  let l := stages G n
  let p := enumP n
  let b := decideSign (WithExtras G l) p
  let w := witnessList b p ((b,p)::l)
  refine ⟨max (contextBound w) t.pb,Or.inr ⟨n+1,?_⟩⟩
  unfold stages
  simp [nameList,n,l,p,b,w]

theorem no_both {G : Signed → Prop} (h : Consistent G) {p : P} :
    ¬ (G (true,p) ∧ G (false,p)) := by
  intro hh
  apply h [(true,p),(false,p)] (by intro s hs; simp at hs; rcases hs with e|e <;> simp [e,hh.1,hh.2])
  exact Refute.clash (p := p) (by simp) (by simp)

theorem saturation_witness {G : Signed → Prop} (hG : ∀ s, G s → s.2.pb = 0)
    (h : Consistent G) {i : Nat} {p : P} (hf : Saturated G (false,P.all i p)) :
    ∃ k, Saturated G (false,p.inst i k) := by
  let q := P.all i p
  let n := Encodable.encode q
  let l := stages G n
  let b := decideSign (WithExtras G l) q
  have hm : (b,q) ∈ stages G (n+1) := by
    unfold stages
    simp only [n,enumP_encode]
    apply List.mem_cons.mpr; right
    apply witnessList_mono
    simp [b,l,n]
  have hb : b = false := by
    cases e : b with
    | false => rfl
    | true => exact False.elim (no_both (saturated_consistent hG h) ⟨Or.inr ⟨n+1,e ▸ hm⟩,hf⟩)
  refine ⟨contextBound ((false,q)::l),Or.inr ⟨n+1,?_⟩⟩
  unfold stages
  simp only [n,enumP_encode]
  change (false,p.inst i (contextBound ((false,q)::l))) ∈ nameList (witnessList b q ((b,q)::l)) _
  rw [hb]
  simp [witnessList,nameList,q]

end NFUTopos.Deductive

end

section

/- NFUTopos/HenkinGround.lean -/
namespace NFUTopos.Deductive

/- Ground free variables by auxiliary parameter names. The option-valued
   environment leaves bound variables untouched. A quantifier resets exactly
   its bound name, including in formulas with shadowing binders. -/
namespace T

def ground (w : Nat → Option Nat) : T → T
  | .var j => match w j with | none => .var j | some k => .par k
  | .par j => .par j
  | .pair a b => .pair (a.ground w) (b.ground w)

theorem ground_inst (w : Nat → Option Nat) (i k : Nat) (t : T) :
    (t.ground (update w i none)).inst i k = t.ground (update w i (some k)) := by
  induction t with
  | var j =>
    by_cases h : j = i
    · subst j; simp [ground,inst,update]
    · cases hw : w j <;> simp [ground,inst,update,h,hw]
  | par j => rfl
  | pair a b ha hb => simp [ground,inst,ha,hb]

theorem ground_self (w : Nat → Option Nat) (t : T)
    (h : ∀ j, j < t.vb → w j = none) : t.ground w = t := by
  induction t with
  | var j => simp [ground,h j (by simp [vb])]
  | par j => rfl
  | pair a b ha hb =>
    simp only [ground]
    rw [ha (fun j hj => h j (by simp only [vb]; omega)),
      hb (fun j hj => h j (by simp only [vb]; omega))]
end T

namespace P

def ground (w : Nat → Option Nat) : P → P
  | .eq a b => .eq (a.ground w) (b.ground w)
  | .mem a b => .mem (a.ground w) (b.ground w)
  | .isSet a => .isSet (a.ground w)
  | .code a b => .code (a.ground w) (b.ground w)
  | .bot => .bot
  | .imp a b => .imp (a.ground w) (b.ground w)
  | .all i a => .all i (a.ground (update w i none))

theorem ground_inst (w : Nat → Option Nat) (i k : Nat) (p : P) :
    (p.ground (update w i none)).inst i k = p.ground (update w i (some k)) := by
  induction p generalizing w with
  | eq a b => simp [ground,inst,T.ground_inst]
  | mem a b => simp [ground,inst,T.ground_inst]
  | isSet a => simp [ground,inst,T.ground_inst]
  | code a b => simp [ground,inst,T.ground_inst]
  | bot => rfl
  | imp a b ha hb => simp [ground,inst,ha,hb]
  | all j a ha =>
    by_cases h : j=i
    · subst j; simp [ground,inst,update_shadow]
    · simp only [ground,inst,h,if_false]
      rw [update_comm w i j none none (Ne.symm h),ha,
        update_comm w j i none (some k) h]

theorem ground_self (w : Nat → Option Nat) (p : P)
    (h : ∀ j, j < p.vb → w j = none) : p.ground w = p := by
  induction p generalizing w with
  | eq a b =>
    simp only [ground]; rw [a.ground_self w (fun j hj => h j (by simp only [vb]; omega)),
      b.ground_self w (fun j hj => h j (by simp only [vb]; omega))]
  | mem a b =>
    simp only [ground]; rw [a.ground_self w (fun j hj => h j (by simp only [vb]; omega)),
      b.ground_self w (fun j hj => h j (by simp only [vb]; omega))]
  | isSet a => simp [ground,a.ground_self w h]
  | code a b =>
    simp only [ground]; rw [a.ground_self w (fun j hj => h j (by simp only [vb]; omega)),
      b.ground_self w (fun j hj => h j (by simp only [vb]; omega))]
  | bot => rfl
  | imp a b ha hb =>
    simp only [ground]; rw [ha w (fun j hj => h j (by simp only [vb]; omega)),
      hb w (fun j hj => h j (by simp only [vb]; omega))]
  | all i a ha =>
    simp only [ground]
    rw [ha (update w i none)]
    intro j hj
    by_cases he : j=i
    · simp [update,he]
    · simp only [update,he,if_false]; exact h j (by simp only [vb]; omega)

theorem ground_allMany (w : Nat → Option Nat) (is : List Nat) (p : P) :
    (allMany is p).ground w = allMany is (p.ground (fun j => if j ∈ is then none else w j)) := by
  induction is generalizing w with
  | nil => simp [allMany]
  | cons i is ih =>
    change P.all i ((allMany is p).ground (update w i none)) = _
    rw [ih]
    have he : (fun j => if j ∈ is then none else update w i none j) =
        (fun j => if j ∈ i :: is then none else w j) := by
      funext j; by_cases h : j ∈ is <;> by_cases e : j=i <;> simp_all [update]
    rw [he]; rfl

theorem ground_close (w : Nat → Option Nat) (p : P) : p.close.ground w = p.close := by
  unfold close
  rw [ground_allMany,ground_self]
  intro j hj; simp [List.mem_range,hj]

end P
end NFUTopos.Deductive

end

section

/- NFUTopos/HenkinTruth.lean -/
namespace NFUTopos.Deductive

/-- The exact saturation properties obtained by the previous finite construction. -/
structure Henkin (H : Signed → Prop) : Prop where
  consistent : Consistent H
  decides : ∀ p, H (true,p) ∨ H (false,p)
  witness : ∀ i p, H (false,P.all i p) → ∃ k, H (false,p.inst i k)
  names : ∀ t, ∃ k, H (true,P.eq (.par k) t)

theorem saturation_henkin {G : Signed → Prop} (hG : ∀ s, G s → s.2.pb = 0)
    (h : Consistent G) : Henkin (Saturated G) :=
  ⟨saturated_consistent hG h,saturation_decides G,
    fun _ _ => saturation_witness hG h,saturation_names G⟩

theorem Equates.mono {l r : Context} {a b : T} (h : Equates l a b)
    (hr : ∀ s ∈ l, s ∈ r) : Equates r a b := by
  induction h with
  | hyp hm => exact .hyp (hr _ hm)
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂

namespace Henkin
variable {H : Signed → Prop} (h : Henkin H)

def Pos (H : Signed → Prop) (p : P) : Prop := H (true,p)

include h in
theorem neg_iff {p : P} : H (false,p) ↔ ¬ Pos H p := by
  constructor
  · intro hf hp; exact no_both h.consistent ⟨hp,hf⟩
  · intro hn; exact (h.decides p).resolve_left hn

include h in
theorem pos_of_refute_neg (p : P) (l : Context) (hl : ∀ s ∈ l, H s)
    (hr : Refute ((false,p)::l)) : Pos H p := by
  classical
  by_contra hn
  apply h.consistent ((false,p)::l) _ hr
  intro s hs
  rcases List.mem_cons.mp hs with hs|hs
  · subst s; exact h.neg_iff.mpr hn
  · exact hl s hs

include h in
theorem posEqOf {l : Context} {a b : T} (hl : ∀ s ∈ l, H s)
    (he : Equates l a b) : Pos H (P.eq a b) := by
  apply h.pos_of_refute_neg _ l hl
  apply Refute.eqFalse (he.mono (fun s hs => List.mem_cons.mpr (Or.inr hs)))
  simp

include h in
theorem eq_refl (a : T) : Pos H (P.eq a a) :=
  h.posEqOf (l:=[]) (by simp) (.refl a)
include h in
theorem eq_symm {a b : T} (he : Pos H (P.eq a b)) : Pos H (P.eq b a) := by
  apply h.posEqOf (l:=[(true,P.eq a b)])
  · intro s hs; simpa using (List.mem_singleton.mp hs).symm ▸ he
  · exact .symm (.hyp (by simp))
include h in
theorem eq_trans {a b c : T} (he : Pos H (P.eq a b)) (hf : Pos H (P.eq b c)) :
    Pos H (P.eq a c) := by
  apply h.posEqOf (l:=[(true,P.eq a b),(true,P.eq b c)])
  · intro s hs; simp at hs; rcases hs with hs|hs <;> subst s <;> assumption
  · exact .trans (b := b) (.hyp (by simp)) (.hyp (by simp))
include h in
theorem eq_pair {a b c d : T} (he : Pos H (P.eq a c)) (hf : Pos H (P.eq b d)) :
    Pos H (P.eq (.pair a b) (.pair c d)) := by
  apply h.posEqOf (l:=[(true,P.eq a c),(true,P.eq b d)])
  · intro s hs; simp at hs; rcases hs with hs|hs <;> subst s <;> assumption
  · exact .pair (.hyp (by simp)) (.hyp (by simp))

include h in
theorem eq_congr {a b c d : T} (he : Pos H (P.eq a c)) (hf : Pos H (P.eq b d)) :
    Pos H (P.eq a b) ↔ Pos H (P.eq c d) :=
  ⟨fun hab => h.eq_trans (h.eq_trans (h.eq_symm he) hab) hf,
    fun hcd => h.eq_trans (h.eq_trans he hcd) (h.eq_symm hf)⟩

include h in
theorem mem_move {a b c d : T} (he : Pos H (P.eq a c)) (hf : Pos H (P.eq b d))
    (hm : Pos H (P.mem a b)) : Pos H (P.mem c d) := by
  apply h.pos_of_refute_neg _ [(true,P.eq a c),(true,P.eq b d),(true,P.mem a b)]
  · intro s hs; simp at hs; rcases hs with hs|hs|hs <;> subst s <;> assumption
  · exact Refute.memClash (a := a) (b := b) (c := c) (d := d) (.hyp (by simp)) (.hyp (by simp)) (by simp) (by simp)
include h in
theorem mem_congr {a b c d : T} (he : Pos H (P.eq a c)) (hf : Pos H (P.eq b d)) :
    Pos H (P.mem a b) ↔ Pos H (P.mem c d) :=
  ⟨h.mem_move he hf,h.mem_move (h.eq_symm he) (h.eq_symm hf)⟩

include h in
theorem set_move {a b : T} (he : Pos H (P.eq a b)) (hs : Pos H (P.isSet a)) :
    Pos H (P.isSet b) := by
  apply h.pos_of_refute_neg _ [(true,P.eq a b),(true,P.isSet a)]
  · intro s hm; simp at hm; rcases hm with hm|hm <;> subst s <;> assumption
  · exact Refute.setClash (a := a) (b := b) (.hyp (by simp)) (by simp) (by simp)
include h in
theorem set_congr {a b : T} (he : Pos H (P.eq a b)) :
    Pos H (P.isSet a) ↔ Pos H (P.isSet b) :=
  ⟨h.set_move he,h.set_move (h.eq_symm he)⟩

include h in
theorem code_move {a b c d : T} (he : Pos H (P.eq a c)) (hf : Pos H (P.eq b d))
    (hm : Pos H (P.code a b)) : Pos H (P.code c d) := by
  apply h.pos_of_refute_neg _ [(true,P.eq a c),(true,P.eq b d),(true,P.code a b)]
  · intro s hs; simp at hs; rcases hs with hs|hs|hs <;> subst s <;> assumption
  · exact Refute.codeClash (a := a) (b := b) (c := c) (d := d) (.hyp (by simp)) (.hyp (by simp)) (by simp) (by simp)
include h in
theorem code_congr {a b c d : T} (he : Pos H (P.eq a c)) (hf : Pos H (P.eq b d)) :
    Pos H (P.code a b) ↔ Pos H (P.code c d) :=
  ⟨h.code_move he hf,h.code_move (h.eq_symm he) (h.eq_symm hf)⟩

include h in
theorem not_bot : ¬ Pos H P.bot := by
  intro hp
  exact h.consistent [(true,P.bot)] (by intro s hs; simpa using (List.mem_singleton.mp hs).symm ▸ hp)
    (Refute.bot (by simp))

include h in
theorem pos_imp (p q : P) : Pos H (P.imp p q) ↔ (Pos H p → Pos H q) := by
  classical
  constructor
  · intro hi hp
    apply h.pos_of_refute_neg _ [(true,P.imp p q),(true,p)]
    · intro s hs; simp at hs; rcases hs with hs|hs <;> subst s <;> assumption
    · apply Refute.impTrue (p:=p) (q:=q) (by simp)
      · exact Refute.clash (p := p) (by simp) (by simp)
      · exact Refute.clash (p := q) (by simp) (by simp)
  · intro hi
    by_contra hn
    have hf := h.neg_iff.mpr hn
    by_cases hp : Pos H p
    · have hq := hi hp
      apply h.consistent [(false,P.imp p q),(true,q)]
        (by intro s hs; simp at hs; rcases hs with hs|hs <;> subst s <;> assumption)
      apply Refute.impFalse (p:=p) (q:=q) (by simp)
      exact Refute.clash (p := q) (by simp) (by simp)
    · have hp' := h.neg_iff.mpr hp
      apply h.consistent [(false,P.imp p q),(false,p)]
        (by intro s hs; simp at hs; rcases hs with hs|hs <;> subst s <;> assumption)
      apply Refute.impFalse (p:=p) (q:=q) (by simp)
      exact Refute.clash (p := p) (by simp) (by simp)

include h in
theorem pos_all (i : Nat) (p : P) : Pos H (P.all i p) ↔ ∀ k, Pos H (p.inst i k) := by
  classical
  constructor
  · intro ha k
    apply h.pos_of_refute_neg _ [(true,P.all i p)]
    · intro s hs; simpa using (List.mem_singleton.mp hs).symm ▸ ha
    · apply Refute.allTrue (i := i) (p := p) k (by simp)
      exact Refute.clash (p := p.inst i k) (by simp) (by simp)
  · intro ha
    by_contra hn
    obtain ⟨k,hk⟩ := h.witness i p (h.neg_iff.mpr hn)
    exact (h.neg_iff.mp hk) (ha k)

noncomputable def termName (t : T) : Nat := Classical.choose (h.names t)
theorem name_eq (t : T) : Pos H (P.eq (.par (h.termName t)) t) :=
  Classical.choose_spec (h.names t)

-- The Henkin domain is a quotient of the auxiliary parameter names.
def nameSetoid : Setoid Nat where
  r i j := Pos H (P.eq (.par i) (.par j))
  iseqv := ⟨fun i => h.eq_refl _,fun he => h.eq_symm he,fun he hf => h.eq_trans he hf⟩

abbrev Dom := Quotient h.nameSetoid

def cls (i : Nat) : h.Dom := Quotient.mk h.nameSetoid i

theorem cls_eq {i j : Nat} : h.cls i = h.cls j ↔ Pos H (P.eq (.par i) (.par j)) :=
  ⟨Quotient.exact,@Quotient.sound _ h.nameSetoid i j⟩

instance : Nonempty h.Dom := ⟨h.cls 0⟩

theorem pairName_congr {i j k l : Nat}
    (hi : Pos H (P.eq (.par i) (.par k))) (hj : Pos H (P.eq (.par j) (.par l))) :
    h.cls (h.termName (.pair (.par i) (.par j))) = h.cls (h.termName (.pair (.par k) (.par l))) := by
  apply h.cls_eq.mpr
  exact h.eq_trans (h.eq_trans (h.name_eq _) (h.eq_pair hi hj)) (h.eq_symm (h.name_eq _))

noncomputable def pairOp (x y : h.Dom) : h.Dom :=
  Quotient.liftOn₂ x y (fun i j => h.cls (h.termName (.pair (.par i) (.par j))))
    (fun _ _ _ _ hi hj => h.pairName_congr hi hj)

def memOp (x y : h.Dom) : Prop :=
  Quotient.liftOn₂ x y (fun i j => Pos H (P.mem (.par i) (.par j)))
    (fun _ _ _ _ hi hj => propext (h.mem_congr hi hj))

def setOp (x : h.Dom) : Prop :=
  Quotient.liftOn x (fun i => Pos H (P.isSet (.par i)))
    (fun _ _ hi => propext (h.set_congr hi))

def codeOp (x y : h.Dom) : Prop :=
  Quotient.liftOn₂ x y (fun i j => Pos H (P.code (.par i) (.par j)))
    (fun _ _ _ _ hi hj => propext (h.code_congr hi hj))

noncomputable def interpretation : Interpretation h.Dom :=
  ⟨h.memOp,h.setOp,h.pairOp,h.codeOp⟩

@[simp] theorem pair_cls (i j : Nat) : h.interpretation.pair (h.cls i) (h.cls j) =
    h.cls (h.termName (.pair (.par i) (.par j))) := rfl
@[simp] theorem mem_cls (i j : Nat) : h.interpretation.mem (h.cls i) (h.cls j) ↔
    Pos H (P.mem (.par i) (.par j)) := Iff.rfl
@[simp] theorem set_cls (i : Nat) : h.interpretation.isSet (h.cls i) ↔
    Pos H (P.isSet (.par i)) := Iff.rfl
@[simp] theorem code_cls (i j : Nat) : h.interpretation.code (h.cls i) (h.cls j) ↔
    Pos H (P.code (.par i) (.par j)) := Iff.rfl

theorem term_value (v : Nat → Nat) (t : T) :
    t.eval h.interpretation (h.cls ∘ v) h.cls = h.cls (h.termName (t.ground (some ∘ v))) := by
  induction t with
  | var i =>
    change h.cls (v i) = h.cls (h.termName (.par (v i)))
    exact h.cls_eq.mpr (h.eq_symm (h.name_eq _))
  | par i =>
    change h.cls i = h.cls (h.termName (.par i))
    exact h.cls_eq.mpr (h.eq_symm (h.name_eq _))
  | pair a b ha hb =>
    simp only [T.eval,T.ground,ha,hb,pair_cls]
    apply h.cls_eq.mpr
    exact h.eq_trans (h.eq_trans (h.name_eq _) (h.eq_pair (h.name_eq _) (h.name_eq _)))
      (h.eq_symm (h.name_eq _))

/-- Truth lemma for arbitrary named formulas and assignments of parameter names.
    Grounding and its instantiation lemma handle even reused binder names. -/
theorem truth (v : Nat → Nat) (p : P) :
    p.eval h.interpretation (h.cls ∘ v) h.cls ↔ Pos H (p.ground (some ∘ v)) := by
  induction p generalizing v with
  | eq a b =>
    simp only [P.eval,P.ground,h.term_value,h.cls_eq]
    exact h.eq_congr (h.name_eq _) (h.name_eq _)
  | mem a b =>
    simp only [P.eval,P.ground,h.term_value,h.mem_cls]
    exact h.mem_congr (h.name_eq _) (h.name_eq _)
  | isSet a =>
    simp only [P.eval,P.ground,h.term_value,h.set_cls]
    exact h.set_congr (h.name_eq _)
  | code a b =>
    simp only [P.eval,P.ground,h.term_value,h.code_cls]
    exact h.code_congr (h.name_eq _) (h.name_eq _)
  | bot => exact ⟨False.elim,h.not_bot⟩
  | imp a b ha hb => simp only [P.eval,P.ground,ha,hb,h.pos_imp]
  | all i p hp =>
    simp only [P.eval,P.ground,h.pos_all,P.ground_inst]
    have hv (k : Nat) : h.cls ∘ update v i k = update (h.cls ∘ v) i (h.cls k) := by
      funext j; by_cases he : j=i <;> simp [Function.comp_def,update,he]
    have hw (k : Nat) : some ∘ update v i k = update (some ∘ v) i (some k) := by
      funext j; by_cases he : j=i <;> simp [Function.comp_def,update,he]
    constructor
    · intro ha k
      rw [← hw k,← hp (update v i k),hv k]
      exact ha (h.cls k)
    · intro ha x
      induction x using Quotient.inductionOn with
      | _ k =>
        change p.eval h.interpretation (update (h.cls ∘ v) i (h.cls k)) h.cls
        rw [← hv k,hp,hw k]
        exact ha k

end Henkin

/-- Completeness for every parameter-free theory of universally closed formulas.
    The model is small (a quotient of Nat), so the result matches HasZFCModel's
    universe level exactly. -/
theorem model_of_con (Th : P → Prop)
    (hparam : ∀ p, Th p → p.pb = 0)
    (hclosed : ∀ p, Th p → ∀ w, p.ground w = p)
    (hc : Con Th) : ∃ U : Type, Nonempty U ∧ ∃ I : Interpretation U,
      ∃ v c : Nat → U, ∀ p, Th p → p.eval I v c := by
  let G := PositiveTheory Th
  have hG : ∀ s, G s → s.2.pb = 0 := fun s hs => hparam s.2 hs.2
  let h := saturation_henkin hG hc
  let v : Nat → Nat := fun _ => 0
  refine ⟨h.Dom,inferInstance,h.interpretation,h.cls ∘ v,h.cls,?_⟩
  intro p hp
  apply (h.truth v p).mpr
  rw [hclosed p hp]
  exact Or.inl ⟨rfl,hp⟩

/-- The missing source consistency bridge, from an explicit finite proof
    predicate to the exact frozen semantic ZFC axioms. -/
theorem hasZFCModel_of_con (hc : ConZFC) : HasZFCModel := by
  obtain ⟨U,hn,I,v,c,h⟩ := model_of_con ZFCTheory
    (fun _ hp => zfcTheory_pb hp)
    (fun p hp w => by obtain ⟨q,hq,rfl⟩ := hp; exact P.ground_close w _) hc
  exact ⟨U,I.mem,(zfcTheory_iff I v c hn).mp h⟩

/-- Both directions of the syntactic/semantic bridge for the exact source. -/
theorem conZFC_iff_hasModel : ConZFC ↔ HasZFCModel :=
  ⟨hasZFCModel_of_con,conZFC_of_model⟩

/-- The same calculus is complete for the full expanded target language, not
    just for pure membership formulas. -/
theorem target_axioms_model_of_con (hc : ConTarget) :
    ∃ U : Type, ∃ N : Expansion U, N.Axioms := by
  obtain ⟨U,hn,I,v,c,h⟩ := model_of_con TargetTheory
    (fun _ hp => targetTheory_pb hp)
    (fun p hp w => by obtain ⟨q,hq,rfl⟩ := hp; exact P.ground_close w _) hc
  let N : Expansion U := { toSignature := ⟨I.mem,I.isSet,I.pair⟩, F := I.code }
  exact ⟨U,N,(targetTheory_iff N v c hn).mp h⟩

theorem conTarget_iff_hasAxiomsModel : ConTarget ↔ (∃ U : Type, ∃ N : Expansion U, N.Axioms) := by
  constructor
  · exact target_axioms_model_of_con
  · rintro ⟨U,N,h⟩; exact conTarget_of_axioms h


end NFUTopos.Deductive

end

section

/- NFUTopos/SyntacticGoals.lean -/
namespace NFUTopos
/-- Exact new syntactic consistency endpoint, with the explicit finite
    tableau calculus and the full frozen first-order axiom encodings. -/
def RelativeSyntacticGoal : Prop := Deductive.ConZFC → Deductive.ConTarget
end NFUTopos

end

section

/- NFUTopos.lean -/


end

section

/- Solution.lean -/
namespace NFUTopos
/-- The categorical endpoint is supplied as uncompiled proof source. -/
theorem topos_from_axioms : ToposFromAxiomsGoal := topos_from_axioms_proof
/-- Exact frozen semantic endpoint: source written, uncompiled. -/
theorem relative_model_consistency : RelativeModelGoal := ZFCConcrete.relative_model_consistency_proof
/-- Exact syntactic endpoint. No model existence, automorphism or Henkin
    hypothesis is added to the source consistency premise. -/
theorem relative_syntactic_consistency : RelativeSyntacticGoal := by
  intro hz
  have hm : HasZFCModel := Deductive.hasZFCModel_of_con hz
  obtain ⟨U,N,hN,_⟩ := relative_model_consistency hm
  exact Deductive.conTarget_of_axioms hN
end NFUTopos

end

section

/- NFUETCS.lean -/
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

end

section

/- NFUTopos/ETCSBridge.lean -/
namespace NFUTopos.ETCSBridge
universe u
variable {U : Type u}
open NFUETCS (Val put)

def varName (t i : Nat) : Nat := 2 * Nat.pair t i

theorem varName_eq {t i s j : Nat} : varName t i = varName s j ↔ t = s ∧ i = j := by
  unfold varName
  constructor
  · intro h
    have he : Nat.pair t i = Nat.pair s j := by omega
    have hp := congrArg Nat.unpair he
    simpa only [Nat.unpair_pair, Prod.mk.injEq] using hp
  · rintro ⟨rfl,rfl⟩
    rfl

def termParams : {t : Nat} → NFUETCS.Term U t → List (Nat × U)
  | _, .var _ => []
  | t, .param a => [(t,a)]
  | _, .pair a b => termParams a ++ termParams b

def params : NFUETCS.Formula U → List (Nat × U)
  | .equal a b | .member a b => termParams a ++ termParams b
  | .seth a => termParams a
  | .bot => []
  | .conj p q | .disj p q | .impl p q | .bi p q => params p ++ params q
  | .neg p | .existsE _ _ p | .forallE _ _ p => params p

def eraseTerm (name : Nat × U → Nat) : {t : Nat} → NFUETCS.Term U t → Term
  | t, .var i => .var (varName t i)
  | t, .param a => .var (name (t,a))
  | _, .pair a b => .pair (eraseTerm name a) (eraseTerm name b)

def neg (p : Formula) : Formula := .imp p .bot
def conj (p q : Formula) : Formula := neg (.imp p (neg q))
def disj (p q : Formula) : Formula := .imp (neg p) q

@[simp] theorem eval_neg (N : Signature U) (w : Nat → U) (p : Formula) :
    (neg p).eval N w ↔ ¬ p.eval N w := Iff.rfl
@[simp] theorem eval_conj (N : Signature U) (w : Nat → U) (p q : Formula) :
    (conj p q).eval N w ↔ p.eval N w ∧ q.eval N w := by
  classical
  simp only [conj, eval_neg, Formula.eval]
  tauto
@[simp] theorem eval_disj (N : Signature U) (w : Nat → U) (p q : Formula) :
    (disj p q).eval N w ↔ p.eval N w ∨ q.eval N w := by
  classical
  simp only [disj, Formula.eval, eval_neg]
  tauto

def erase (name : Nat × U → Nat) : NFUETCS.Formula U → Formula
  | .equal a b => .eq (eraseTerm name a) (eraseTerm name b)
  | .member a b => .mem (eraseTerm name a) (eraseTerm name b)
  | .seth a => .isSet (eraseTerm name a)
  | .bot => .bot
  | .conj p q => conj (erase name p) (erase name q)
  | .disj p q => disj (erase name p) (erase name q)
  | .neg p => neg (erase name p)
  | .impl p q => .imp (erase name p) (erase name q)
  | .bi p q => conj (.imp (erase name p) (erase name q)) (.imp (erase name q) (erase name p))
  | .existsE t i p => neg (.all (varName t i) (neg (erase name p)))
  | .forallE t i p => .all (varName t i) (erase name p)

def lang (N : Signature U) : NFUETCS.Lang U := ⟨N.mem,N.isSet,N.pair⟩

theorem term_eval (N : Signature U) (name : Nat × U → Nat)
    (w : Nat → U) (v : Val U) (hv : ∀ t i, w (varName t i) = v t i)
    {t : Nat} (a : NFUETCS.Term U t)
    (hp : ∀ p ∈ termParams a, w (name p) = p.2) :
    (eraseTerm name a).eval N w = a.eval (lang N) v := by
  induction a with
  | var i => simpa [eraseTerm,Term.eval,NFUETCS.Term.eval] using hv t i
  | param x => simpa [eraseTerm,Term.eval,NFUETCS.Term.eval] using hp (t,x) (by simp [termParams])
  | pair a b ha hb =>
    simp only [termParams] at hp
    simp only [eraseTerm, Term.eval, NFUETCS.Term.eval, lang]
    rw [ha (fun p h => hp p (List.mem_append_left _ h)),
      hb (fun p h => hp p (List.mem_append_right _ h))]
    rfl

theorem eval_erase (N : Signature U) (name : Nat × U → Nat)
    (hf : ∀ p t i, name p ≠ varName t i) (p : NFUETCS.Formula U)
    (w : Nat → U) (v : Val U) (hv : ∀ t i, w (varName t i) = v t i)
    (hp : ∀ a ∈ params p, w (name a) = a.2) :
    (erase name p).eval N w ↔ p.eval (lang N) v := by
  classical
  induction p generalizing w v with
  | equal a b | member a b =>
    simp only [erase, Formula.eval, NFUETCS.Formula.eval, lang]
    rw [term_eval N name w v hv a (fun p h => hp p (List.mem_append_left _ h)),
      term_eval N name w v hv b (fun p h => hp p (List.mem_append_right _ h))]
    rfl
  | seth a => simp [erase, Formula.eval, NFUETCS.Formula.eval, lang, term_eval N name w v hv a hp]
  | bot => rfl
  | conj p q ha hb | disj p q ha hb | impl p q ha hb | bi p q ha hb =>
    have e₁ := ha w v hv (fun a h => hp a (List.mem_append_left _ h))
    have e₂ := hb w v hv (fun a h => hp a (List.mem_append_right _ h))
    simp [erase, Formula.eval, NFUETCS.Formula.eval, e₁, e₂, iff_iff_implies_and_implies]
  | neg p ih => simp [erase, NFUETCS.Formula.eval, ih w v hv hp]
  | existsE t i p ih | forallE t i p ih =>
    have he (x : U) := ih (update w (varName t i) x) (put v t i x)
      (fun s j => by simp [update, put, varName_eq, hv])
      (fun a ha => by simp [update, hf, hp a ha])
    first
    | simpa only [erase, eval_neg, Formula.eval, NFUETCS.Formula.eval, he, not_forall, not_not]
    | simp only [erase, Formula.eval, NFUETCS.Formula.eval, he]

theorem term_typed (name : Nat × U → Nat) (lev : Nat → Int)
    (hv : ∀ t i, lev (varName t i) = (t : Int))
    {t : Nat} (a : NFUETCS.Term U t) (hp : ∀ p ∈ termParams a, lev (name p) = (p.1 : Int)) :
    (eraseTerm name a).wellTyped lev ∧ (eraseTerm name a).level lev = (t : Int) := by
  induction a with
  | var i => simp [eraseTerm,Term.wellTyped,Term.level,hv]
  | param x => simpa [eraseTerm,Term.wellTyped,Term.level] using hp (t,x) (by simp [termParams])
  | pair a b ha hb =>
    simp only [termParams] at hp
    obtain ⟨ha, ea⟩ := ha (fun p h => hp p (List.mem_append_left _ h))
    obtain ⟨hb, eb⟩ := hb (fun p h => hp p (List.mem_append_right _ h))
    simpa only [eraseTerm, Term.wellTyped, Term.level] using And.intro (And.intro ha (And.intro hb (ea.trans eb.symm))) ea

theorem erase_typed (name : Nat × U → Nat) (lev : Nat → Int)
    (hv : ∀ t i, lev (varName t i) = (t : Int))
    (p : NFUETCS.Formula U) (hp : ∀ a ∈ params p, lev (name a) = (a.1 : Int)) :
    (erase name p).stratified lev := by
  induction p with
  | equal a b | member a b =>
    obtain ⟨ha,ea⟩ := term_typed name lev hv a (fun p h => hp p (List.mem_append_left _ h))
    obtain ⟨hb,eb⟩ := term_typed name lev hv b (fun p h => hp p (List.mem_append_right _ h))
    exact ⟨ha,hb,by rw [ea,eb] <;> simp⟩
  | seth a => exact (term_typed name lev hv a hp).1
  | bot => trivial
  | conj p q ha hb | disj p q ha hb | impl p q ha hb | bi p q ha hb =>
    have h₁ := ha (fun a h => hp a (List.mem_append_left _ h))
    have h₂ := hb (fun a h => hp a (List.mem_append_right _ h))
    simp [erase, conj, disj, neg, Formula.stratified, h₁, h₂]
  | neg p ih | existsE _ _ p ih | forallE _ _ p ih =>
    simp [erase, neg, Formula.stratified, ih hp]

theorem comprehension (N : Signature U) (h : Comprehension N) (t : Nat)
    (p : NFUETCS.Formula U) (v : Val U) :
    ∃ a, N.isSet a ∧ ∀ x, N.mem x a ↔ p.eval (lang N) (put v t 0 x) := by
  classical
  let ps := params p
  let name (a : Nat × U) := 2 * ps.idxOf a + 1
  let get (i : Nat) := (ps[i]?).getD (0,v 0 0)
  let w (i : Nat) := if i % 2 = 0 then v (Nat.unpair (i/2)).1 (Nat.unpair (i/2)).2 else (get (i/2)).2
  let lev (i : Nat) : Int := if i % 2 = 0 then (Nat.unpair (i/2)).1 else (get (i/2)).1
  have he (t i : Nat) : w (varName t i) = v t i := by
    have hmod : (2 * Nat.pair t i) % 2 = 0 := by omega
    have hdiv : (2 * Nat.pair t i) / 2 = Nat.pair t i := by omega
    simp [w,varName,hmod,hdiv,Nat.unpair_pair]
  have hl (t i : Nat) : lev (varName t i) = (t : Int) := by
    have hmod : (2 * Nat.pair t i) % 2 = 0 := by omega
    have hdiv : (2 * Nat.pair t i) / 2 = Nat.pair t i := by omega
    simp [lev,varName,hmod,hdiv,Nat.unpair_pair]
  have hget (a : Nat × U) (ha : a ∈ ps) : get (name a / 2) = a := by
    have hi := List.idxOf_lt_length_iff.mpr ha
    have hdiv : name a / 2 = ps.idxOf a := by dsimp [name]; omega
    simp [get,hdiv,List.getElem?_eq_getElem hi]
  have hn (a : Nat × U) (s j : Nat) : name a ≠ varName s j := by
    simp only [name,varName]
    omega
  have hw (a : Nat × U) (ha : a ∈ ps) : w (name a) = a.2 := by
    have hm : name a % 2 ≠ 0 := by dsimp [name]; omega
    simp [w,hm,hget a ha]
  have ht (a : Nat × U) (ha : a ∈ ps) : lev (name a) = (a.1 : Int) := by
    have hm : name a % 2 ≠ 0 := by dsimp [name]; omega
    simp [lev,hm,hget a ha]
  obtain ⟨a,ha,hm⟩ := h (erase name p) lev w (varName t 0) (erase_typed name lev hl p ht)
  refine ⟨a,ha,fun x => (hm x).trans (eval_erase N name hn p _ _ ?_ ?_)⟩
  · intro s j
    simp [update,put,varName_eq,he]
  · intro b hb
    simp [update,hn,hw b hb]

def theory {N : Expansion U} (h : N.Axioms) : NFUETCS.Theory U where
  L := lang N.toSignature
  inhabited := h.base.nonempty
  mem_set := h.base.sethood _ _
  ext := h.base.extensionality _ _
  pair_inj := h.base.pair_injective _ _ _ _
  comp := comprehension N.toSignature h.base.comprehension
  F := N.F
  empty_pair := h.base.empty_pair
  F1 := h.f1 _ _ _ _
  F2 := h.f2 _ _
  F3 := h.f3 _
  F4 := h.f4 _ _ _ _
  LF := by
    intro a ha hd
    obtain ⟨g,hg,he⟩ := h.lf a ⟨ha,hd⟩
    refine ⟨g,hg,fun x y => ⟨?_,?_⟩⟩
    · intro hp
      obtain ⟨a,b,ha,hb,hab⟩ := (he _).mp hp
      obtain ⟨rfl,rfl⟩ := h.base.pair_injective _ _ _ _ hab
      exact ⟨ha,hb⟩
    · exact fun ⟨hx,hy⟩ => (he _).mpr ⟨x,y,hx,hy,rfl⟩
  PR := by
    intro a ha hd
    obtain ⟨e,r,he,hr,hs,hu⟩ := h.pr a ⟨ha,hd⟩
    refine ⟨e,r,he.1,he.2,hr,?_,?_⟩
    · intro z hz
      obtain ⟨x,y,hx,hy,heq⟩ := hs z hz
      exact ⟨x,y,heq,hx,hy⟩
    · intro b hb hsub
      obtain ⟨x,hx,hrep,huniq⟩ := hu b ⟨hb,hsub⟩
      exact ⟨x,⟨hx,hrep⟩,fun y ⟨hy,hyrep⟩ => huniq y hy hyrep⟩

end NFUTopos.ETCSBridge

end

section

/- NFUTopos/ETCSCategory.lean -/
namespace NFUTopos.ETCSBridge
universe u
variable {U : Type u} {N : Expansion U} (h : N.Axioms)

theorem coded_iff {a b g : U} (ha : N.object a) (hb : N.object b) :
    (theory h).FMapOn a b g ↔ N.morphism a b g := by
  constructor
  · rintro ⟨hs,hmem,ht,hu⟩
    refine ⟨ha,hb,hs,?_,?_⟩
    · intro z hz
      obtain ⟨x,y,p,q,he,hx,hy,hp,hq⟩ := hmem z hz
      exact ⟨x,y,p,q,hx,hy,hp,hq,he⟩
    · intro x hx
      obtain ⟨y,p,q,hy,hp,hq,he⟩ := ht x hx
      refine ⟨y,hy,⟨p,q,hp,hq,he⟩,?_⟩
      rintro y' hy' ⟨p',q',hp',hq',he'⟩
      exact (hu x y y' p q p' q' hx hy hy' hp hq hp' hq' he he').symm
  · intro hg
    refine ⟨hg.2.2.1,?_,?_,?_⟩
    · intro z hz
      obtain ⟨x,y,p,q,hx,hy,hp,hq,he⟩ := hg.2.2.2.1 z hz
      exact ⟨x,y,p,q,he,hx,hy,hp,hq⟩
    · intro x hx
      obtain ⟨y,hy,⟨p,q,hp,hq,he⟩,_⟩ := hg.2.2.2.2 x hx
      exact ⟨y,p,q,hy,hp,hq,he⟩
    · intro x y y' p q p' q' hx hy hy' hp hq hp' hq' he he'
      obtain ⟨z,_,_,hu⟩ := hg.2.2.2.2 x hx
      exact (hu y hy ⟨p,q,hp,hq,he⟩).trans (hu y' hy' ⟨p',q',hp',hq',he'⟩).symm

theorem corresponds_iff {a b g r : U} (hg : N.morphism a b g) :
    (theory h).Corresponds a b g r ↔
      ∀ x y, (theory h).Edge r x y ↔ N.edge g x y := by
  constructor
  · intro he x y
    exact (he x y).trans ⟨fun h' => h'.2.2, fun h' =>
      ⟨(N.edge_typed h hg h').1,(N.edge_typed h hg h').2,h'⟩⟩
  · intro he x y
    exact (he x y).trans ⟨fun h' => ⟨(N.edge_typed h hg h').1,
      (N.edge_typed h hg h').2,h'⟩,fun h' => h'.2.2⟩

/-- The original coded morphisms and the ETCS graph morphisms have the same
typed edges. Identity and composition therefore use the same edge equations. -/
def GraphAgreement : Prop :=
  (∀ a b r, N.object a → N.object b → (theory h).MapOn a b r →
    UniqueWitness (fun g => N.morphism a b g ∧ ∀ x y, (theory h).Edge r x y ↔ N.edge g x y)) ∧
  (∀ a b g, N.morphism a b g →
    UniqueWitness (fun r => (theory h).MapOn a b r ∧ ∀ x y, (theory h).Edge r x y ↔ N.edge g x y))

theorem graph_agreement : GraphAgreement h := by
  constructor
  · intro a b r ha hb hr
    obtain ⟨g,hg,he,hu⟩ := (theory h).unique_encoding ha hb hr
    have hm := (coded_iff h ha hb).mp hg
    refine ⟨g,⟨hm,(corresponds_iff h hm).mp he⟩,?_⟩
    intro k hk
    exact hu k ((coded_iff h ha hb).mpr hk.1) ((corresponds_iff h hk.1).mpr hk.2)
  · intro a b g hg
    obtain ⟨r,hr,he,hu⟩ := (theory h).unique_decoding hg.1 hg.2.1
      ((coded_iff h hg.1 hg.2.1).mpr hg)
    exact ⟨r,⟨hr,(corresponds_iff h hg).mp he⟩,fun k hk =>
      hu k hk.1 ((corresponds_iff h hg).mpr hk.2)⟩

end NFUTopos.ETCSBridge

end

section

/- NFUTopos/CombinedGoals.lean -/
namespace NFUTopos

/-- Both stages hold for a single carrier and a single expansion of NFU.
The ETCS graph presentation is identified with the original coded category. -/
def HasETCSTargetModel : Prop :=
  ∃ (U : Type) (N : Expansion U) (h : N.Axioms),
    N.products ∧ N.ElementaryTopos ∧ N.Nondegenerate ∧ N.AllSetsObjects ∧
    N.AllSetsIsObject ∧ N.NoDomainSet ∧ N.NoEmptyDomainSet ∧ N.NoDominatingObject ∧
    ETCSBridge.GraphAgreement h ∧ (ETCSBridge.theory h).AmbientChoice ∧
    (ETCSBridge.theory h).FourProperties

def RelativeETCSModelGoal : Prop := HasZFCModel → HasETCSTargetModel

/-- The original syntactic target and the stronger semantic conclusion are
obtained from one model constructed from tableau consistency of ZFC. -/
def RelativeETCSConsistencyGoal : Prop :=
  Deductive.ConZFC → Deductive.ConTarget ∧ HasETCSTargetModel

def ConditionalETCSGoal : Prop :=
  ∀ (U : Type) (N : Expansion U) (h : N.Axioms),
    N.ElementaryTopos ∧ ETCSBridge.GraphAgreement h ∧
    ((ETCSBridge.theory h).FourProperties ↔ (ETCSBridge.theory h).AmbientChoice)

def SchemaCoverageGoal : Prop :=
  ∀ (U : Type) (N : Signature U) (p : Formula) (t : Nat → Int), p.stratified t →
    ∃ (d : Nat → Nat) (q : NFUETCS.Formula U), ∀ v : NFUETCS.Val U,
      q.eval (ETCSBridge.lang N) v ↔ p.eval N (fun i => v (d i) i)

end NFUTopos

end

section

/- NFUTopos/ETCSChoice.lean -/
namespace NFUTopos.ZFCConcrete
open ZFFormula
universe u
variable {W : Type u} {m : W → W → Prop}
open Data (taggedPairCode eval_taggedPair)

/-- Input slots 0 and 1 are the output value and its fiber. Slot 2 is
the source graph and slot 3 is the marker used for NFU ordered pairs. -/
def fiberCode : ZFFormula :=
  .all 4 ((.mem 4 1 : ZFFormula).iff
    ((.mem 4 2 : ZFFormula).conj (.ex 5 (taggedPairCode 5 0 3 4))))

theorem eval_fiberCode (d : Data m) (v : Nat → W) :
    fiberCode.eval m v ↔ ∀ e, m e (v 1) ↔ m e (v 2) ∧ ∃ x, e = ZFFiniteRecursion.opair d.zfc (v 3) (ZFFiniteRecursion.opair d.zfc x (v 0)) := by
  simp [fiberCode, update, eval_taggedPair d.zfc, Data.pairVal, Data.tag]

theorem fiber_family (d : Data m) (B G : W) :
    ∃ C, ∀ f, m f C ↔ ∃ y, m y B ∧
      ∀ e, m e f ↔ m e G ∧ ∃ x, e = d.pairVal x y := by
  let v : Nat → W := fun i => if i = 2 then G else d.V
  have he (y f : W) : fiberCode.eval m (update (update v 0 y) 1 f) ↔
      ∀ e, m e f ↔ m e G ∧ ∃ x, e = d.pairVal x y := by
    simp [eval_fiberCode d, update, v, Data.pairVal, Data.tag]
  have hex (y : W) : ∃ f, ∀ e, m e f ↔ m e G ∧ ∃ x, e = d.pairVal x y := by
    let p := ZFFormula.ex 5 (taggedPairCode 5 0 3 4)
    obtain ⟨f,hf⟩ := d.zfc.separation p (update v 0 y) 4 G
    refine ⟨f,fun e => (hf e).trans ?_⟩
    simp [p, update, v, eval_taggedPair d.zfc, Data.pairVal, Data.tag]
  obtain ⟨C,hC⟩ := d.zfc.replacement fiberCode v 0 1 B (by decide) (by
    intro y _
    obtain ⟨f,hf⟩ := hex y
    refine ⟨f,(he y f).mpr hf,?_⟩
    intro f' hf'
    exact d.zfc.extensionality _ _ (fun e => ((he y f').mp hf' e).trans (hf e).symm))
  exact ⟨C,fun f => by simpa only [he] using hC f⟩

namespace Data

variable (d : Data m) (hN : d.presentation.expansion.Axioms)
local notation "M" => ETCSBridge.theory hN

theorem ambient_choice : (M).AmbientChoice := by
  intro a b g _ hb hg hsurj
  obtain ⟨B,hB⟩ := (d.represent (fun y => (M).mem y b)).mpr ⟨b,hb,fun _ => Iff.rfl⟩
  obtain ⟨G,hG⟩ := (d.represent (fun e => (M).mem e g)).mpr ⟨g,hg.set,fun _ => Iff.rfl⟩
  obtain ⟨C,hC⟩ := fiber_family d B G
  have members {f y e : W} (hf : ∀ e, m e f ↔ m e G ∧ ∃ x, e = d.pairVal x y)
      (he : m e f) :
      ∃ x z : d.El, z.val = y ∧ e = ((M).pair x z).val ∧ (M).Edge g x z := by
    obtain ⟨hG',x,hx⟩ := (hf e).mp he
    obtain ⟨w,hw,hwg⟩ := (hG e).mp hG'
    obtain ⟨x',z',he',_,_⟩ := hg.typed w hwg
    have heq : d.pairVal x'.val z'.val = d.pairVal x y := by
      exact (congrArg Subtype.val he').symm.trans (hw.trans hx)
    have hz := (ZFFiniteRecursion.opair_inj d.zfc (ZFFiniteRecursion.opair_inj d.zfc heq).2).2
    exact ⟨x',z',hz,hw.symm.trans (congrArg Subtype.val he'),(by change (M).mem ((M).pair x' z') g; rwa [← he'])⟩
  have into {f : W} {x y : d.El}
      (hf : ∀ e, m e f ↔ m e G ∧ ∃ z, e = d.pairVal z y.val)
      (he : (M).Edge g x y) : m ((M).pair x y).val f :=
    (hf _).mpr ⟨(hG _).mpr ⟨_,rfl,he⟩,x.val,rfl⟩
  obtain ⟨c,hc⟩ := d.zfc.choice C (by
    intro f hf
    obtain ⟨y,hy,hfy⟩ := (hC f).mp hf
    obtain ⟨z,rfl,hz⟩ := (hB y).mp hy
    obtain ⟨x,hx⟩ := hsurj z hz
    exact ⟨_,into hfy hx⟩) (by
    intro f f' hf hf' hne e he he'
    obtain ⟨y,_,hy⟩ := (hC f).mp hf
    obtain ⟨y',_,hy'⟩ := (hC f').mp hf'
    obtain ⟨x,z,hz,hep,_⟩ := members hy he
    obtain ⟨x',z',hz',hep',_⟩ := members hy' he'
    have hv : d.pairVal x.val z.val = d.pairVal x'.val z'.val := hep.symm.trans hep'
    have hzz := (ZFFiniteRecursion.opair_inj d.zfc (ZFFiniteRecursion.opair_inj d.zfc hv).2).2
    have eyy : y = y' := hz.symm.trans (hzz.trans hz')
    rw [← eyy] at hy'
    exact hne (d.zfc.extensionality _ _ (fun e => (hy e).trans (hy' e).symm)))
  have pick (y : d.El) (hy : (M).mem y b) :
      ∃ x, ((M).Edge g x y ∧ m ((M).pair x y).val c) ∧
          ∀ z, (M).Edge g z y ∧ m ((M).pair z y).val c → z = x := by
    let v : Nat → W := fun i => if i = 0 then y.val else if i = 2 then G else d.V
    obtain ⟨f,hf⟩ := d.zfc.separation (ZFFormula.ex 5 (taggedPairCode 5 0 3 4)) v 4 G
    have hfy (e : W) : m e f ↔ m e G ∧ ∃ x, e = d.pairVal x y.val := by
      simpa [v,update,eval_taggedPair d.zfc,Data.pairVal,Data.tag] using hf e
    have hfC := (hC f).mpr ⟨y.val,(hB _).mpr ⟨y,rfl,hy⟩,hfy⟩
    obtain ⟨e,hef,hec,heu⟩ := hc f hfC
    obtain ⟨x,y',hyy,hep,hgxy⟩ := members hfy hef
    have hyy' : y' = y := Subtype.ext hyy
    subst y'
    refine ⟨x,⟨hgxy,hep ▸ hec⟩,?_⟩
    intro z hz
    have hpair := (heu _ (into hfy hz.1) hz.2).trans hep
    exact Subtype.ext (ZFFiniteRecursion.opair_inj d.zfc (ZFFiniteRecursion.opair_inj d.zfc hpair).2).1
  obtain ⟨k,hk,hkc⟩ := (d.represent (fun e => m e.val c)).mp (by
    have hi := d.internal_sep (.mem 0 1) (fun _ => c) 0
    simpa [ZFFormula.eval,update] using hi)
  let P (y x : d.El) := (M).Edge g x y ∧ m ((M).pair x y).val c
  let f : NFUETCS.Formula d.El := .conj (NFUETCS.Theory.edgeF 0 2 1 g)
    (.member (.pair (.var (t := 0) 2) (.var (t := 0) 1)) (.param (t := 1) k))
  obtain ⟨r,hr⟩ := (M).makeGraph 0 f P (by
    intro e
    change (NFUETCS.Theory.graphF 0 f).eval (M).L (NFUETCS.put (M).valuation 0 0 e) ↔ _
    simp only [NFUETCS.Theory.graphF, f, NFUETCS.Theory.edgeF, NFUETCS.Theory.v,
      NFUETCS.Theory.k, NFUETCS.Formula.eval, NFUETCS.Term.eval, NFUETCS.put]
    have hkc' (w : d.El) : (M).L.mem w k ↔ m w.val c := hkc w
    simp [P,NFUETCS.Theory.Edge,NFUETCS.Theory.pair,NFUETCS.Theory.mem,hkc'])
  have hm : (M).MapOn b a r := (M).map_of_spec hr
    (fun _ _ h => ⟨((M).bounds hg h.1).2,((M).bounds hg h.1).1⟩)
    (fun y hy => by obtain ⟨x,hx,_⟩ := pick y hy; exact ⟨x,hx⟩)
    (fun y x z hx hz => by
      obtain ⟨w,_,hw⟩ := pick y ((M).bounds hg hx.1).2
      exact (hw x hx).trans (hw z hz).symm)
  refine ⟨r,hm,?_⟩
  intro y z
  constructor
  · rintro ⟨x,hrx,hgx⟩
    have hp := ((M).edge_spec hr y x).mp hrx
    exact ⟨((M).bounds hg hp.1).2,hg.single hp.1 hgx⟩
  · rintro ⟨hy,rfl⟩
    obtain ⟨x,hx,_⟩ := pick y hy
    exact ⟨x,((M).edge_spec hr y x).mpr hx,hx.1⟩

end Data
end NFUTopos.ZFCConcrete

end

section

/- NFUTopos/ETCSCoverage.lean -/
namespace NFUTopos.ETCSBridge
open Deductive.TargetCode (finiteTy finite_certificate)
universe u

private theorem finiteTy_ge (xs : List Int) (i : Nat) :
    -(xs.map Int.natAbs).sum ≤ finiteTy xs i := by
  induction xs generalizing i with
  | nil => simp [finiteTy]
  | cons x xs ih =>
    cases i with
    | zero =>
      simp [finiteTy]
      omega
    | succ i =>
      simpa [finiteTy] using (show -((x.natAbs : Int) + (xs.map Int.natAbs).sum) ≤
        finiteTy xs i by have := ih i; omega)

private theorem level_shift (d : Nat → Int) (c : Int) (a : Term) :
    a.level (fun i => d i + c) = a.level d + c := by
  induction a with
  | var => rfl
  | pair a b ha hb => exact ha

private theorem typed_shift (d : Nat → Int) (c : Int) (a : Term) :
    a.wellTyped d → a.wellTyped (fun i => d i + c) := by
  induction a with
  | var => exact id
  | pair a b ha hb =>
    rintro ⟨h₁,h₂,e⟩
    exact ⟨ha h₁,hb h₂,by simp only [level_shift,e]⟩

private theorem strat_shift (d : Nat → Int) (c : Int) (p : Formula) :
    p.stratified d → p.stratified (fun i => d i + c) := by
  induction p with
  | eq a b | mem a b =>
    rintro ⟨ha,hb,e⟩
    exact ⟨typed_shift d c a ha,typed_shift d c b hb,by simp only [level_shift]; omega⟩
  | isSet a => exact typed_shift d c a
  | bot => exact id
  | imp p q hp hq => exact fun h => ⟨hp h.1,hq h.2⟩
  | all i p hp => exact hp

theorem natural_stratification (p : Formula) (t : Nat → Int) (h : p.stratified t) :
    ∃ d : Nat → Nat, p.stratified (fun i => (d i : Int)) := by
  obtain ⟨xs,hxs⟩ := finite_certificate p t h
  let c : Int := (xs.map Int.natAbs).sum
  refine ⟨fun i => (finiteTy xs i + c).toNat,?_⟩
  have he : (fun i => ((finiteTy xs i + c).toNat : Int)) = fun i => finiteTy xs i + c := by
    funext i
    apply Int.toNat_of_nonneg
    have h := finiteTy_ge xs i
    omega
  rw [he]
  exact strat_shift _ c p hxs

section
variable {U : Type u} (d : Nat → Nat)

@[reducible] private def levelNat : Term → Nat
  | .var i => d i
  | .pair a _ => levelNat a

private theorem levelNat_eq (a : Term) :
    (levelNat d a : Int) = a.level (fun i => (d i : Int)) := by
  induction a with
  | var => rfl
  | pair a b ha hb => exact ha

private def castTerm {n k : Nat} (e : n = k) (a : NFUETCS.Term U n) : NFUETCS.Term U k :=
  e ▸ a

@[simp] private theorem eval_castTerm {n k : Nat} (e : n = k)
    (a : NFUETCS.Term U n) (L : NFUETCS.Lang U) (v : NFUETCS.Val U) :
    (castTerm e a).eval L v = a.eval L v := by
  cases e
  rfl

private def raiseTerm (a : Term) (h : a.wellTyped (fun i => (d i : Int))) :
    NFUETCS.Term U (levelNat d a) :=
  match a with
  | .var i => .var i
  | .pair a b => .pair (raiseTerm a h.1) (castTerm
      (by have e := h.2.2; rw [← levelNat_eq d a, ← levelNat_eq d b] at e; change levelNat d b = levelNat d a; omega)
      (raiseTerm b h.2.1))

private theorem raiseTerm_eval (N : Signature U) (v : NFUETCS.Val U)
    (a : Term) (h : a.wellTyped (fun i => (d i : Int))) :
    (raiseTerm d a h).eval (lang N) v = a.eval N (fun i => v (d i) i) := by
  induction a with
  | var i => simp [raiseTerm, levelNat, NFUETCS.Term.eval, Term.eval]
  | pair a b ha hb =>
    simp only [raiseTerm, levelNat]
    simp only [NFUETCS.Term.eval, Term.eval, eval_castTerm, ha, hb]
    rfl

private def raise (p : Formula) (h : p.stratified (fun i => (d i : Int))) :
    NFUETCS.Formula U :=
  match p with
  | .eq a b => .equal (raiseTerm d a h.1) (castTerm
      (by have e := h.2.2; rw [← levelNat_eq d a, ← levelNat_eq d b] at e; omega)
      (raiseTerm d b h.2.1))
  | .mem a b => .member (raiseTerm d a h.1) (castTerm
      (by have e := h.2.2; rw [← levelNat_eq d a, ← levelNat_eq d b] at e; omega)
      (raiseTerm d b h.2.1))
  | .isSet a => .seth (raiseTerm d a h)
  | .bot => .bot
  | .imp p q => .impl (raise p h.1) (raise q h.2)
  | .all i p => .forallE (d i) i (raise p h)

/-- The old NFU schema is covered by the typed vocabulary for every
valuation and every quantifier depth. This direction needs no parameters. -/
theorem typed_formula_covers (N : Signature U) (p : Formula)
    (h : p.stratified (fun i => (d i : Int))) :
    ∃ q : NFUETCS.Formula U, ∀ v : NFUETCS.Val U,
      q.eval (lang N) v ↔ p.eval N (fun i => v (d i) i) := by
  refine ⟨raise d p h,?_⟩
  intro v
  induction p generalizing v with
  | eq a b | mem a b =>
    simp only [raise, NFUETCS.Formula.eval, Formula.eval, eval_castTerm, raiseTerm_eval] <;> rfl
  | isSet a =>
    change a.wellTyped (fun i => (d i : Int)) at h
    change N.isSet ((raiseTerm d a h).eval (lang N) v) ↔ _
    rw [raiseTerm_eval]
    rfl
  | bot => rfl
  | imp p q hp hq => simp [raise, NFUETCS.Formula.eval, Formula.eval, hp,hq]
  | all i p hp =>
    have he (x : U) : (fun j => NFUETCS.put v (d i) i x (d j) j) =
        update (fun j => v (d j) j) i x := by
      funext j
      by_cases hj : j = i <;> simp [NFUETCS.put,update,hj]
    simp only [raise, NFUETCS.Formula.eval, Formula.eval]
    exact forall_congr' (fun x => (hp h _).trans (by rw [he x]))

end

theorem frozen_formula_covers {U : Type u} (N : Signature U) (p : Formula)
    (t : Nat → Int) (h : p.stratified t) :
    ∃ (d : Nat → Nat) (q : NFUETCS.Formula U), ∀ v : NFUETCS.Val U,
      q.eval (lang N) v ↔ p.eval N (fun i => v (d i) i) := by
  obtain ⟨d,hd⟩ := natural_stratification p t h
  obtain ⟨q,hq⟩ := typed_formula_covers d N p hd
  exact ⟨d,q,hq⟩

end NFUTopos.ETCSBridge

end

section

/- AuditNFUETCS.lean -/
namespace NFUETCS.Audit

universe u
variable {U : Type u}

-- Binding uses both the type index and the numeric variable name.
theorem lookup_bound (env : Val U) (t name : Nat) (x : U) :
    put env t name x t name = x := by
  simp [put]

theorem lookup_other (env : Val U) (t name s other : Nat) (x : U)
    (h : ¬ (s = t ∧ other = name)) : put env t name x s other = env s other := by
  simp [put, h]

theorem lookup_shadowed (env : Val U) (t name : Nat) (x y : U) :
    put (put env t name x) t name y = put env t name y := by
  funext s other
  by_cases h : s = t ∧ other = name <;> simp [put, h]

-- Erasure retains each variable's lexical identity while dropping type
-- constraints from the first-order term and formula constructors.
inductive FirstTerm (U : Type u) where
  | var : Nat × Nat → FirstTerm U
  | param : U → FirstTerm U
  | pair : FirstTerm U → FirstTerm U → FirstTerm U

def FirstTerm.eval (L : Lang U) (env : Val U) : FirstTerm U → U
  | .var (t, name) => env t name
  | .param x => x
  | .pair a b => L.pair (eval L env a) (eval L env b)

def eraseTerm : {t : Nat} → Term U t → FirstTerm U
  | t, .var name => .var (t, name)
  | _, .param x => .param x
  | _, .pair a b => .pair (eraseTerm a) (eraseTerm b)

@[simp] theorem eraseTerm_eval (L : Lang U) (env : Val U) {t : Nat} (p : Term U t) :
    (eraseTerm p).eval L env = p.eval L env := by
  induction p <;> simp_all [eraseTerm, FirstTerm.eval, Term.eval]

inductive FirstFormula (U : Type u) where
  | equal : FirstTerm U → FirstTerm U → FirstFormula U
  | member : FirstTerm U → FirstTerm U → FirstFormula U
  | seth : FirstTerm U → FirstFormula U
  | bot : FirstFormula U
  | conj : FirstFormula U → FirstFormula U → FirstFormula U
  | disj : FirstFormula U → FirstFormula U → FirstFormula U
  | neg : FirstFormula U → FirstFormula U
  | impl : FirstFormula U → FirstFormula U → FirstFormula U
  | bi : FirstFormula U → FirstFormula U → FirstFormula U
  | existsE : Nat × Nat → FirstFormula U → FirstFormula U
  | forallE : Nat × Nat → FirstFormula U → FirstFormula U

def FirstFormula.eval (L : Lang U) (env : Val U) : FirstFormula U → Prop
  | .equal a b => a.eval L env = b.eval L env
  | .member a b => L.mem (a.eval L env) (b.eval L env)
  | .seth a => L.isSet (a.eval L env)
  | .bot => False
  | .conj a b => eval L env a ∧ eval L env b
  | .disj a b => eval L env a ∨ eval L env b
  | .neg a => ¬ eval L env a
  | .impl a b => eval L env a → eval L env b
  | .bi a b => eval L env a ↔ eval L env b
  | .existsE (t, name) p => ∃ x, eval L (put env t name x) p
  | .forallE (t, name) p => ∀ x, eval L (put env t name x) p

def eraseFormula : Formula U → FirstFormula U
  | .equal a b => .equal (eraseTerm a) (eraseTerm b)
  | .member a b => .member (eraseTerm a) (eraseTerm b)
  | .seth a => .seth (eraseTerm a)
  | .bot => .bot
  | .conj a b => .conj (eraseFormula a) (eraseFormula b)
  | .disj a b => .disj (eraseFormula a) (eraseFormula b)
  | .neg a => .neg (eraseFormula a)
  | .impl a b => .impl (eraseFormula a) (eraseFormula b)
  | .bi a b => .bi (eraseFormula a) (eraseFormula b)
  | .existsE t name p => .existsE (t, name) (eraseFormula p)
  | .forallE t name p => .forallE (t, name) (eraseFormula p)

theorem eraseFormula_eval (L : Lang U) (env : Val U) (p : Formula U) :
    (eraseFormula p).eval L env ↔ p.eval L env := by
  induction p generalizing env <;> simp_all [eraseFormula, FirstFormula.eval, Formula.eval]

-- The induction property ranges over internal sets. The recursor is an
-- internal set-coded graph, with uniqueness as equality in the model.
theorem induction_and_recursion (M : Theory U) :
    ∃ n z s, M.Obj n ∧ M.mem z n ∧ M.MapOn n n s ∧ M.Inj s ∧
      (∀ x, ¬ M.Edge s x z) ∧
      (∀ i, M.isSet i → M.Sub i n → M.mem z i →
        (∀ x y, M.mem x i → M.Edge s x y → M.mem y i) → M.Sub n i) ∧
      (∀ a a0 f, M.Obj a → M.mem a0 a → M.MapOn a a f →
        ∃ r, M.Recursor n z s a a0 f r ∧ ∀ h, M.Recursor n z s a a0 f h → h = r) := by
  obtain ⟨n,z,s,pn⟩ := M.peano_object
  exact ⟨n,z,s,pn.obj,pn.zero,pn.succ,pn.inj,pn.no_pred,pn.induction,
    fun _ _ _ _ ha0 fm => M.recursion pn ha0 fm⟩

theorem conditional_endpoint (M : Theory U) :
    ((∀ a b g, M.isSet a → M.isSet b → M.MapOn a b g → M.Surj b g →
      ∃ r, M.SectionOf a b g r) ↔ M.FourProperties) :=
  M.four_properties_iff_choice.symm

end NFUETCS.Audit

#print axioms NFUETCS.Audit.lookup_bound
#print axioms NFUETCS.Audit.lookup_other
#print axioms NFUETCS.Audit.lookup_shadowed
#print axioms NFUETCS.Audit.induction_and_recursion
#print axioms NFUETCS.Audit.conditional_endpoint
#print axioms NFUETCS.Audit.eraseTerm_eval
#print axioms NFUETCS.Audit.eraseFormula_eval

end

section

/- Combined.lean -/
/-!
# From consistency of ZFC to an NFU F topos with four ETCS properties

The original endpoints are imported from Solution. The combined model theorem
reuses the original closed-shift witness so the topos and the ETCS properties
hold in the same NFU expansion. Splitting Choice in this witness comes from
the internal ZFC choice set for the disjoint fibers of each graph.
-/
namespace NFUTopos

theorem etcs_from_axioms : ConditionalETCSGoal := by
  intro U N h
  exact ⟨Expansion.elementary_topos h,ETCSBridge.graph_agreement h,
    (ETCSBridge.theory h).four_properties_iff_choice⟩

theorem relative_etcs_model : RelativeETCSModelGoal := by
  intro h
  obtain ⟨W,m,d,⟨s⟩⟩ := ZFCConcrete.exists_shift_frame h
  let N := d.presentation.expansion
  have hN : N.Axioms :=
    d.presentation.full_axioms_from_shift s.shiftData d.nonempty d.sethood d.extensionality
  have choice := d.ambient_choice hN
  exact ⟨d.El,N,hN,Expansion.products_from_axioms hN,Expansion.elementary_topos hN,
    Expansion.nondegenerate hN,Expansion.sets_are_objects hN,Expansion.all_sets_is_object hN,
    Expansion.no_domain_set hN,Expansion.no_empty_domain_set hN,Expansion.no_dominating_object hN,
    ETCSBridge.graph_agreement hN,choice,(ETCSBridge.theory hN).four_properties choice⟩

theorem relative_etcs_consistency : RelativeETCSConsistencyGoal := by
  intro h
  have hm := relative_etcs_model (Deductive.hasZFCModel_of_con h)
  have hc : Deductive.ConTarget := by
    obtain ⟨U,N,hN,_⟩ := hm
    exact Deductive.conTarget_of_axioms hN
  exact ⟨hc,hm⟩

theorem etcs_schema_coverage : SchemaCoverageGoal :=
  fun _ => ETCSBridge.frozen_formula_covers

end NFUTopos

end
