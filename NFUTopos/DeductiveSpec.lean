import NFUTopos.ZFCFormulaSpec
import Mathlib.Tactic.DeriveEncodable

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
