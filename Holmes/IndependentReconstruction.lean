import Holmes.IndependentFiniteOperations
import Holmes.ExactTargetV1

namespace Holmes.RankData

open ReferenceTargetSyntax IndependentReference
open ModelTheory.ZCSourceSyntax.Relational

universe u
variable {U : Type u} (D : RankData U)

/-- The recovery relation has exactly the ordered pairs of recovered
    membership, including a sethood requirement on the relation code. -/
def ExactRecovery (s e : D.A) : Prop :=
  D.BSet e.val ∧ ∀ z : D.A, D.Bmem z.val e.val ↔
    ∃ x y : D.A, z.val = D.Bpair x.val y.val ∧ D.ARec s x y

theorem reference_recovery_exact (ρ : Val D.A) (s e n : Nat)
    (hs : s < n) (he : e < n) :
    D.RefEval ρ (RecoveryGraph s e n) ↔ D.ExactRecovery (ρ s) (ρ e) := by
  simp (config := { maxSteps := 100000 }) (disch := omega) only
    [RecoveryGraph,ExactRecovery,andF,allF,exF,iffF,setF,memF,eval_ex,eval_conj,
      eval_iff,eval,D.reference_pair,D.reference_rec_raw,put_here,put_elsewhere,
      ambientSet,ambientMember,Subtype.ext_iff,ambientPair,ambientUPair,Bpair,Bsingle]

/-- The semantic reference binds one common S. The categorical clauses are
    expressed on actual ambient graph codes by their universal properties. -/
structure ReconstructionReference : Prop where
  witnesses : ∃ i s e objects sets universal : D.A,
    D.AEndo i s sets ∧ D.ExactRecovery s e ∧ D.ALargeSets s objects sets universal ∧
      D.AETCS s ∧ FiniteOperations (D.ARec s)

theorem reference_reconstruction_adequate (ρ : Val D.A) :
    D.RefEval ρ reconstructionWithFiniteOps ↔ D.ReconstructionReference := by
  have core :
      D.RefEval ρ reconstructionWithFiniteOps ↔
        ∃ i s e objects sets universal : D.A,
          D.AEndo i s sets ∧ D.ExactRecovery s e ∧ D.ALargeSets s objects sets universal ∧
            D.AETCS s ∧ FiniteOperations (D.ARec s) := by
    simp (config := { maxSteps := 100000 }) (disch := omega) only
      [reconstructionWithFiniteOps,exF,andF,eval_ex,eval_conj,
        D.reference_endo,D.reference_recovery_exact,D.reference_large,D.ref_etcs,
        D.reference_finite_operations_adequate,put_here,put_elsewhere]
  exact core.trans ⟨fun h => ⟨h⟩, ReconstructionReference.witnesses⟩

end Holmes.RankData

namespace Holmes.ReferenceTargetSyntax

open Syntactic
open ModelTheory.ZCSourceSyntax.Relational

theorem comprehension_closed (φ : NFUFormula) : Closed (comprehension φ) := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i hi
  let a := nameMax φ + 1
  let body := ex a (conj (.set a) (.all 0 (iff (.mem 0 a) φ)))
  change i ∈ freeVars (Protected.closeWith (List.range a) body) at hi
  obtain ⟨hb,hrange⟩ := Protected.free_closeWith _ _ _ hi
  have hφ : i ∈ freeVars φ := by
    simp [body,ex,conj,iff,neg,freeVars] at hb
    grind
  exact hrange (List.mem_range.mpr (Nat.lt_succ_of_le (freeVars_le_nameMax φ i hφ)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem target_v1_sentences {φ : NFUFormula} (h : TargetV1Candidate φ) : Closed φ := by
  cases h with
  | ext | sethood | infinity | choice | reconstruction => rfl
  | comprehension φ _ => exact comprehension_closed φ

end Holmes.ReferenceTargetSyntax
