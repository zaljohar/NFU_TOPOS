import NFUTopos.ZFLogic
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
