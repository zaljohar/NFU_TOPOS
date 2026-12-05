import Holmes.RankHistoryLaws

/-! Adequacy of the actual rank-history formula and the weakened semantic
    source endpoint. Completeness and syntactic target soundness remain
    independent proof obligations. -/
namespace Holmes.ModelTheory
universe u

namespace RankHistoryLaws
variable {U : Type u} (M : Recovered U)

theorem history_iff (l h : U) : History M l h ↔
    (∀ z, M.E z h → ∃ i a, Le M i l ∧ z = M.pair i a) ∧
    (∀ i, Le M i l → ∃ a, M.Edge h i a ∧ ∀ b, M.Edge h i b → b = a) ∧
    (∀ i a, M.Edge h i a → ∀ x, M.E x a ↔ ∃ k b, M.E k i ∧ M.Edge h k b ∧ M.Sub x b) := by
  constructor
  · intro h; exact ⟨h.entries,h.total,h.recur⟩
  · rintro ⟨h1,h2,h3⟩; exact ⟨h1,h2,h3⟩

theorem inductive_iff (w : U) : Inductive M w ↔
    (∃ e, M.E e w ∧ ∀ x, ¬ M.E x e) ∧
    (∀ x, M.E x w → ∃ y, M.E y w ∧ ∀ z, M.E z y ↔ M.E z x ∨ z = x) := by
  constructor
  · intro h; exact ⟨⟨M.empty,h.1,M.mem_empty⟩,h.2⟩
  · rintro ⟨⟨e,he,h⟩,step⟩
    have eq : e = M.empty := M.ext (fun x => ⟨fun hx => False.elim (h x hx),fun hx => False.elim (M.mem_empty x hx)⟩)
    exact ⟨eq ▸ he,step⟩

-- These unfold a fixed first-order formula, rather than adding any model axiom.
set_option maxHeartbeats 2000000 in
theorem rank_certificate_adequate (r : U) : LimitRankSyntax.Holds M r ↔ RankWitness M r := by
  simp [LimitRankSyntax.Holds,LimitRankSyntax.actualLimitRank,LimitRankSyntax.atRank,
    LimitRankSyntax.ordinal,LimitRankSyntax.transitive,LimitRankSyntax.nonzeroLimit,
    LimitRankSyntax.isInductive,LimitRankSyntax.history,LimitRankSyntax.edge,LimitRankSyntax.through,
    Formula.map,Term.map,Formula.eval,Term.eval,put,RankWitness,Ord,Trans,Limit,
    inductive_iff,history_iff,Le,Recovered.Edge,Recovered.Sub,and_imp]

set_option maxHeartbeats 2000000 in
theorem goodAt_adequate (i : Nat) (ρ : Val U) :
    (LimitRankSyntax.goodAt i).eval M.E M.pair ρ ↔ RankWitness M (ρ i) := by
  simp (disch := omega) [show i ≠ i + 1 + 1 by omega,LimitRankSyntax.goodAt,LimitRankSyntax.atRank,
    LimitRankSyntax.ordinal,LimitRankSyntax.transitive,LimitRankSyntax.nonzeroLimit,
    LimitRankSyntax.isInductive,LimitRankSyntax.history,LimitRankSyntax.edge,LimitRankSyntax.through,
    Formula.eval,Term.eval,put,RankWitness,Ord,Trans,Limit,inductive_iff,history_iff,
    Le,Recovered.Edge,Recovered.Sub,and_imp]

end RankHistoryLaws

/-- The nth LR instance asserts a membership-increasing chain of n+1 actual
    infinite limit ranks, each with a represented rank history. This formula
    has no parameters. Kuratowski terms are definitional abbreviations. -/
def LRsentence {A : Type u} (n : Nat) : Formula A :=
  .ex 0 (chainEndFormula LimitRankSyntax.goodAt n 0)

def foundationSentence {A : Type u} : Formula A :=
  .all 0 (.imp (.ex 1 (.mem (v 1) (v 0))) (.ex 1 (.and (.mem (v 1) (v 0))
    (.all 2 (.imp (.mem (v 2) (v 0)) (.not (.mem (v 2) (v 1))))))))

theorem foundationSentence_adequate {U : Type u} (M : Recovered U) (ρ : Val U) :
    (foundationSentence : Formula U).eval M.E M.pair ρ ↔ InternalFoundation M := by
  simp [foundationSentence,InternalFoundation,Formula.eval,Term.eval,put]

theorem LRsentence_adequate {U : Type u} (M : Recovered U) (n : Nat) (ρ : Val U) :
    (LRsentence n).eval M.E M.pair ρ ↔ ∃ r, ChainEnd M.E (LimitRankSyntax.Holds M) n r := by
  have adequate (i : Nat) (σ : Val U) : (LimitRankSyntax.goodAt i).eval M.E M.pair σ ↔
      LimitRankSyntax.Holds M (σ i) :=
    (RankHistoryLaws.goodAt_adequate M i σ).trans (RankHistoryLaws.rank_certificate_adequate M (σ i)).symm
  simp [LRsentence,Formula.eval,chainEnd_eval M (LimitRankSyntax.Holds M) LimitRankSyntax.goodAt adequate,put]

/-- This semantic source interface uses only the Zermelo operations and full
    Separation in Recovered, Foundation, the LR sentence scheme and the
    well-ordering consequence of Choice. No Replacement axiom or external
    infinite rank sequence is an input. -/
noncomputable def sourceSeeds_of_Zermelo_LR {U : Type u} (M : Recovered U)
    (foundation : InternalFoundation M)
    (LR : ∀ n, (LRsentence n : Formula U).eval M.E M.pair (fun _ => M.empty))
    (wellOrder : AllInternalWellOrders M) : SourceSeeds M :=
  sourceSeeds_of_ZC_LR M
    (fun i ρ => (RankHistoryLaws.goodAt_adequate M i ρ).trans
      (RankHistoryLaws.rank_certificate_adequate M (ρ i)).symm)
    foundation
    (fun _ _ hx hy => RankHistoryLaws.rank_linear M foundation
      ((RankHistoryLaws.rank_certificate_adequate M _).1 hx)
      ((RankHistoryLaws.rank_certificate_adequate M _).1 hy))
    (fun _ hr => RankHistoryLaws.rank_closed M foundation ((RankHistoryLaws.rank_certificate_adequate M _).1 hr))
    (fun _ hr => RankHistoryLaws.rank_infinity M foundation ((RankHistoryLaws.rank_certificate_adequate M _).1 hr))
    (fun n => (LRsentence_adequate M n _).1 (LR n))
    wellOrder

/-- Assembly with weaker semantic hypotheses. The proper cofinal filter is
    a metatheoretic input, discharged by the optional Mathlib adapter.
    This is NOT yet a syntactic Con(ZC+Rank+LR) theorem. -/
theorem reconstructed_model_from_Zermelo_LR {U : Type u} (M : Recovered U)
    (foundation : InternalFoundation M)
    (LR : ∀ n, (LRsentence n : Formula U).eval M.E M.pair (fun _ => M.empty))
    (wellOrder : AllInternalWellOrders M)
    (F : TruthFilter (List (Demand SkolemSymbol)))
    (tails : ∀ d, F.large (fun ds => d ∈ ds)) :
    ∃ (W : Type) (D : RankData W), LimitRankSyntax.Holds D.M D.rank ∧
      D.SatisfiesNFU ∧ D.SatisfiesETCS ∧
      ∃ I S, D.EndomorphismWitness I S ∧
        ∀ x y, D.In y → (D.M.E x y ↔ ∃ image,
          D.BEdge S (D.Bsingle y) image ∧ D.Bmem x image) :=
  reconstructed_model_from_ranked_seed_model M (sourceSeeds_of_Zermelo_LR M foundation LR wellOrder) F tails

end Holmes.ModelTheory
