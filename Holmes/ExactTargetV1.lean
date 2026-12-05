import Holmes.RecoveredFiniteOperations

/-! Strengthened candidate encoding of TARGET-v1.md. The previous candidate
is preserved. This family explicitly adds reconstructed finite operations
with the same S. It does not claim a checked equivalence with the English
freeze; that still requires independent reference review. -/
namespace Holmes.ReferenceTargetSyntax
open Holmes.ModelTheory.ZCSourceSyntax.Relational
local infixr:35 " ⋏ " => andF

def reconstructionWithFiniteOps : NFUFormula := (exF fun i => exF fun s => exF fun e =>
  exF fun o => exF fun sall => exF fun v =>
    Endo i s sall ⋏ RecoveryGraph s e ⋏ LargeSets s o sall v ⋏ ETCS s ⋏ RFiniteOps s) 0

inductive TargetV1Candidate : NFUFormula → Prop where
  | ext : TargetV1Candidate extensionality
  | sethood : TargetV1Candidate membershipSethood
  | infinity : TargetV1Candidate infinity
  | choice : TargetV1Candidate choice
  | comprehension (φ : NFUFormula) (h : ∃ τ, LexStrat τ φ) : TargetV1Candidate (comprehension φ)
  | reconstruction : TargetV1Candidate reconstructionWithFiniteOps

end Holmes.ReferenceTargetSyntax

namespace Holmes.RankData
open Holmes.ReferenceTargetSyntax
open Holmes.ModelTheory.ZCSourceSyntax.Relational
universe u
variable {U : Type u} (D : RankData U)

theorem reference_reconstruction_with_finite_ops (H : D.SatisfiesETCS) (ρ : Val D.A) :
    D.RefEval ρ reconstructionWithFiniteOps := by
  obtain ⟨I,S,r,hS,edges,hr,hrSpec,hlarge⟩ := D.same_witness_reference_full
  let i : D.A := ⟨I,D.bset_in hS.1⟩
  let s : D.A := ⟨S,D.bset_in hS.2.2.1.sethood⟩
  let e : D.A := ⟨r,D.bset_in hr⟩
  let o : D.A := ⟨D.O,D.bset_in hlarge.O_set⟩
  let a : D.A := ⟨D.allSets,D.bset_in hlarge.Sall_set⟩
  let v : D.A := ⟨D.V,D.bset_in hlarge.V_set⟩
  have hs : D.CoordinateWitness s := edges
  have hm : ∃ a b, D.BMapOn a b s.val := ⟨I,D.allSets,hS.2.2.1⟩
  have hendo := D.aendo_of_witness (i := i) (s := s) (sall := a) hS rfl
  have hls := D.alarge_of_witness (s := s) (o := o) (sall := a) (v := v) hs hlarge
  have hetcs := D.aetcs hs H
  have hops := D.recovered_finite_ops hs
  simp only [reconstructionWithFiniteOps,exF,andF,eval_ex,eval_conj]
  refine ⟨i,s,e,o,a,v,?_,?_,?_,?_,?_⟩
  · apply (D.reference_endo _ 0 1 4 6 (by decide) (by decide) (by decide)).2
    simpa [put] using hendo
  · apply D.reference_recoveryGraph _ 1 2 6 (by decide) (by decide)
    · simpa [put] using hm
    · simpa [put,e] using hr
    · simpa [put,s,e] using hrSpec
  · apply (D.reference_large _ 1 3 4 5 6 (by decide) (by decide) (by decide) (by decide)).2
    simpa [put] using hls
  · apply (D.ref_etcs _ 1 6 (by decide)).2
    simpa [put] using hetcs
  · apply (D.ref_rfiniteops _ 1 6 (by decide)).2
    simpa [put] using hops

theorem reference_target_v1_model (hNFU : D.SatisfiesNFU) (hETCS : D.SatisfiesETCS) :
    Syntactic.Models D.ambientMember D.ambientSet TargetV1Candidate := by
  intro p hp ρ
  cases hp with
  | ext => exact D.reference_extensionality ρ
  | sethood => exact D.reference_member_sethood ρ
  | infinity => exact D.reference_infinity hNFU.infinity ρ
  | choice => exact D.reference_choice hNFU.choice ρ
  | comprehension φ hφ => exact D.reference_comprehension φ hφ ρ
  | reconstruction => exact D.reference_reconstruction_with_finite_ops hETCS ρ

theorem reference_target_v1_consistent (hNFU : D.SatisfiesNFU) (hETCS : D.SatisfiesETCS) :
    Syntactic.Con TargetV1Candidate :=
  Syntactic.consistent_of_model D.ambientMember D.ambientSet ⟨D.M.empty,D.empty_in⟩
    (D.reference_target_v1_model hNFU hETCS)

end Holmes.RankData

namespace Holmes.Syntactic
open Holmes.ModelTheory
open Holmes.ReferenceTargetSyntax

/-- End-to-end draft, retaining the explicit metatheoretic ultrafilter
input. No source model, Henkin certificate, rank, automorphism or category
satisfaction premise remains. The proof has not been elaborated. -/
theorem relative_consistency_ZC_LR_with_filter
    (hc : Con SourceTheory) (Flt : TruthFilter (List (Demand SkolemSymbol)))
    (tails : ∀ d, Flt.large (fun ds => d ∈ ds)) : Con TargetV1Candidate := by
  obtain ⟨W,D,_,hnfu,hetcs,_⟩ := reconstructed_from_source_con hc Flt tails
  exact D.reference_target_v1_consistent hnfu hetcs

/-- Statement with exactly the source consistency premise. Its proof using
Mathlib's ultrafilter existence is in integration/MathlibFinal.lean. -/
def RelativeConsistencyV1Candidate : Prop := Con SourceTheory → Con TargetV1Candidate

end Holmes.Syntactic
