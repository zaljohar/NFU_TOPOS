import Holmes.FiniteSyntax

/-! Actual rank histories, not just closure of a distinguished set.
    `V_i = ⋃_{k∈i} P(V_k)` works at zero, successor and limit stages.
    Graphs use the source Kuratowski pair. All quantifiers are first-order.
    The parameter of `actualLimitRank` names the last rank in the history. -/
namespace Holmes.ModelTheory
namespace LimitRankSyntax
universe u

-- b is a fresh variable number (larger than all free variables of t).
def transitive {A : Type u} (t : Term A) (b : Nat) : Formula A :=
  .all b (.all (b+1) (.imp (.and (.mem (v b) (v (b+1))) (.mem (v (b+1)) t)) (.mem (v b) t)))

def ordinal {A : Type u} (t : Term A) (b : Nat) : Formula A :=
  .and (transitive t b)
    (.and (.all b (.imp (.mem (v b) t) (transitive (v b) (b+1))))
      (.all b (.all (b+1) (.imp (.and (.mem (v b) t) (.mem (v (b+1)) t))
        (.or (.eq (v b) (v (b+1))) (.or (.mem (v b) (v (b+1))) (.mem (v (b+1)) (v b))))))))

def nonzeroLimit {A : Type u} (t : Term A) (b : Nat) : Formula A :=
  .and (.ex b (.mem (v b) t))
    (.all b (.imp (.mem (v b) t) (.ex (b+1) (.and (.mem (v (b+1)) t) (.mem (v b) (v (b+1)))))))

def isInductive {A : Type u} (t : Term A) (b : Nat) : Formula A :=
  .and (.ex b (.and (.mem (v b) t) (.all (b+1) (.not (.mem (v (b+1)) (v b))))))
    (.all b (.imp (.mem (v b) t) (.ex (b+1) (.and (.mem (v (b+1)) t)
      (.all (b+2) (.iff (.mem (v (b+2)) (v (b+1)))
        (.or (.mem (v (b+2)) (v b)) (.eq (v (b+2)) (v b)))))))))

def edge {A : Type u} (h i a : Term A) : Formula A := .mem (.pair i a) h

def through {A : Type u} (i l : Term A) : Formula A := .or (.mem i l) (.eq i l)

def history {A : Type u} (l h : Term A) (b : Nat) : Formula A :=
  let entries : Formula A := .all b (.imp (.mem (v b) h) (.ex (b+1) (.ex (b+2)
    (.and (through (v (b+1)) l) (.eq (v b) (.pair (v (b+1)) (v (b+2))))))))
  let total : Formula A := .all b (.imp (through (v b) l) (.ex (b+1)
    (.and (edge h (v b) (v (b+1))) (.all (b+2) (.imp (edge h (v b) (v (b+2)))
      (.eq (v (b+2)) (v (b+1))))))))
  let subs : Formula A := .all (b+5) (.imp (.mem (v (b+5)) (v (b+2))) (.mem (v (b+5)) (v (b+4))))
  let rhs : Formula A := .ex (b+3) (.ex (b+4) (.and (.mem (v (b+3)) (v b))
    (.and (edge h (v (b+3)) (v (b+4))) subs)))
  let recur : Formula A := .all b (.all (b+1) (.imp (edge h (v b) (v (b+1)))
    (.all (b+2) (.iff (.mem (v (b+2)) (v (b+1))) rhs))))
  .and entries (.and total recur)

-- l and h are fresh. An isInductive ordinal below l expresses l > omega
-- over Zermelo set theory with Infinity and Foundation.
def atRank {A : Type u} (r : Term A) (b : Nat) : Formula A :=
  .ex b (.ex (b+1)
    (.and (ordinal (v b) (b+2))
      (.and (nonzeroLimit (v b) (b+2))
        (.and (.ex (b+2) (.and (.mem (v (b+2)) (v b)) (isInductive (v (b+2)) (b+3))))
          (.and (history (v b) (v (b+1)) (b+2)) (edge (v (b+1)) (v b) r))))))

def actualLimitRank : Formula Unit := atRank (k ()) 0

def Holds {U : Type u} (M : Recovered U) (r : U) : Prop :=
  (actualLimitRank.map (fun _ => r)).eval M.E M.pair (fun _ => r)

-- The following predicate is also used to formulate the source LR scheme.
def goodAt {A : Type u} (i : Nat) : Formula A := atRank (v i) (i+1)

end LimitRankSyntax
end Holmes.ModelTheory
