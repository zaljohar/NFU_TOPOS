import Holmes.WeakSource

/-! Independently stated source axiom schema for the weaker bound.
    Formulas use Kuratowski terms as definitional abbreviations. This file
    does NOT provide a proof calculus or completeness/soundness; the bridge
    from the exact pure membership sentences to Recovered is still pending. -/
namespace Holmes.ModelTheory.ZCSourceSyntax

abbrev Sentence := Formula Empty

def emptySentence : Sentence := .ex 0 (.all 1 (.not (.mem (v 1) (v 0))))
def extSentence : Sentence := .all 0 (.all 1 (.imp
  (.all 2 (.iff (.mem (v 2) (v 0)) (.mem (v 2) (v 1)))) (.eq (v 0) (v 1))))
def pairSentence : Sentence := .all 0 (.all 1 (.ex 2 (.all 3
  (.iff (.mem (v 3) (v 2)) (.or (.eq (v 3) (v 0)) (.eq (v 3) (v 1)))))))
def unionSentence : Sentence := .all 0 (.ex 1 (.all 2
  (.iff (.mem (v 2) (v 1)) (.ex 3 (.and (.mem (v 3) (v 0)) (.mem (v 2) (v 3)))))))
def powerSentence : Sentence := .all 0 (.ex 1 (.all 2
  (.iff (.mem (v 2) (v 1)) (.all 3 (.imp (.mem (v 3) (v 2)) (.mem (v 3) (v 0)))))))
def infinitySentence : Sentence := .ex 0 (LimitRankSyntax.isInductive (v 0) 1)

-- Rank in the sense that every set is included in some represented rank.
-- No limit-rank or Infinity requirement is inserted into this axiom.
def rankSentence : Sentence := .all 0 (.ex 1 (.ex 2 (.ex 3
  (.and (LimitRankSyntax.ordinal (v 1) 4)
    (.and (LimitRankSyntax.history (v 1) (v 2) 4)
      (.and (LimitRankSyntax.edge (v 2) (v 1) (v 3))
        (.all 4 (.imp (.mem (v 4) (v 0)) (.mem (v 4) (v 3))))))))))

-- Zermelo Choice, in its equivalent well-ordering formulation. The graph
-- is exact, strict and transitive, and every represented nonempty subset
-- has a least element. There is no claim of external well-foundedness.
def choiceSentence : Sentence :=
  let exactGraph : Sentence := .all 2 (.imp (.mem (v 2) (v 1)) (.ex 3 (.ex 4
    (.and (.mem (v 3) (v 0)) (.and (.mem (v 4) (v 0)) (.eq (v 2) (.pair (v 3) (v 4))))))))
  let strict : Sentence := .all 2 (.imp (.mem (v 2) (v 0)) (.not (.mem (.pair (v 2) (v 2)) (v 1))))
  let trans : Sentence := .all 2 (.all 3 (.all 4 (.imp
    (.and (.mem (.pair (v 2) (v 3)) (v 1)) (.mem (.pair (v 3) (v 4)) (v 1)))
    (.mem (.pair (v 2) (v 4)) (v 1)))))
  let linear : Sentence := .all 2 (.all 3 (.imp
    (.and (.mem (v 2) (v 0)) (.mem (v 3) (v 0)))
    (.or (.eq (v 2) (v 3)) (.or (.mem (.pair (v 2) (v 3)) (v 1)) (.mem (.pair (v 3) (v 2)) (v 1))))))
  let least : Sentence := .all 4 (.imp
    (.and (.all 2 (.imp (.mem (v 2) (v 4)) (.mem (v 2) (v 0)))) (.ex 2 (.mem (v 2) (v 4))))
    (.ex 2 (.and (.mem (v 2) (v 4)) (.all 3 (.imp (.mem (v 3) (v 4)) (.not (.mem (.pair (v 3) (v 2)) (v 1))))))))
  .all 0 (.ex 1 (.and exactGraph (.and strict (.and trans (.and linear least)))))

-- Bound every variable name of the schema formula. Overbinding names
-- already bound inside the formula is harmless. The two new container
-- names are fresh, including relative to bound occurrences.
def termMax : Term Empty → Nat
  | .var i => i
  | .par e => nomatch e
  | .pair a b => max (termMax a) (termMax b)

def formulaMax : Sentence → Nat
  | .eq a b | .mem a b => max (termMax a) (termMax b)
  | .bot => 0
  | .and a b | .or a b | .imp a b | .iff a b => max (formulaMax a) (formulaMax b)
  | .not a => formulaMax a
  | .all i a | .ex i a => max i (formulaMax a)

def separationSentence (φ : Sentence) : Sentence :=
  let a := formulaMax φ + 1
  let b := formulaMax φ + 2
  let body : Sentence := .all a (.ex b (.all 0 (.iff (.mem (v 0) (v b))
    (.and (.mem (v 0) (v a)) φ))))
  (List.range (formulaMax φ + 1)).foldr (fun i ψ => .all i ψ) body

/-- No Replacement constructor. LR is indexed by externally standard Nat. -/
inductive SourceAxiom : Sentence → Prop where
  | ext : SourceAxiom extSentence
  | empty : SourceAxiom emptySentence
  | pair : SourceAxiom pairSentence
  | union : SourceAxiom unionSentence
  | power : SourceAxiom powerSentence
  | infinity : SourceAxiom infinitySentence
  | foundation : SourceAxiom foundationSentence
  | choice : SourceAxiom choiceSentence
  | separation (φ : Sentence) : SourceAxiom (separationSentence φ)
  | rank : SourceAxiom rankSentence
  | LR (n : Nat) : SourceAxiom (LRsentence n)

end Holmes.ModelTheory.ZCSourceSyntax
