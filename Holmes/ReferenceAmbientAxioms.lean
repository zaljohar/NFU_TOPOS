import Holmes.ReferenceGraphAdequacy

/-! Reference ambient axioms, including the actual NFU Infinity and Choice
sentences. The underlying graph witnesses are those supplied by SatisfiesNFU.
The final combined NFU satisfaction theorem is still a draft. -/
namespace Holmes.RankData
open Holmes.ReferenceTargetSyntax
open Holmes.ModelTheory.ZCSourceSyntax.Relational
universe u
variable {U : Type u} (D : RankData U)

/-- Restrict the transversal assertion to the actual NFU domain. All missing
outside elements are recovered from membership, never assumed in the domain. -/
theorem ambient_choice_sets (hc : HasChoiceSets D.Bmem D.BSet) :
    HasChoiceSets D.ambientMember D.ambientSet := by
  intro family hf hnonempty hdisjoint
  obtain ⟨selected,hs,hsub,hchoose⟩ := hc family.val hf (by
    intro a ha
    obtain ⟨hsa,x,hx⟩ := hnonempty ⟨a,D.bmem_in ha⟩ ha
    exact ⟨hsa,x.val,hx⟩) (by
    intro a b x ha hb hx hy
    exact congrArg Subtype.val (hdisjoint ⟨a,D.bmem_in ha⟩ ⟨b,D.bmem_in hb⟩ ⟨x,D.bmem_in hx⟩ ha hb hx hy))
  refine ⟨⟨selected,D.bset_in hs⟩,hs,?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,hxa⟩ := hsub x.val hx
    exact ⟨⟨a,D.bmem_in ha⟩,ha,hxa⟩
  · intro a ha
    obtain ⟨x,hxa,hxs,hu⟩ := hchoose a.val ha
    exact ⟨⟨x,D.bmem_in hxa⟩,hxa,hxs,fun y hy hys => Subtype.ext (hu y.val hy hys)⟩

theorem reference_choice (hc : HasChoiceSets D.Bmem D.BSet) (ρ : Val D.Ambient) :
    D.RefEval ρ choice := by
  have h := D.ambient_choice_sets hc
  simpa (config := { decide := true }) only [choice,HasChoiceSets,allF,exF,andF,impF,setF,memF,eqF,eval_ex,eval_conj,eval,
    put,ite_false,ite_true,and_imp] using h

/-- The exact reference Infinity assertion (a represented injection missing
one represented point) follows from the baseline NFU Infinity witness. -/
theorem reference_infinity (h : D.NFUDedekindInfinity) (ρ : Val D.Ambient) :
    D.RefEval ρ infinity := by
  obtain ⟨a,z,f,ha,hz,hf,hinj,hmiss⟩ := h
  let A : D.Ambient := ⟨a,D.bset_in ha⟩
  let Z : D.Ambient := ⟨z,D.bmem_in hz⟩
  let G : D.Ambient := ⟨f,D.bset_in hf.sethood⟩
  simp only [infinity,exF,andF,eval_ex,eval_conj]
  refine ⟨A,Z,G,?_,?_,?_,?_⟩
  · apply (D.reference_mapOn _ _ _ _ _ (by decide) (by decide) (by decide)).2
    simpa [AmbientMap,put,A,G] using (show D.BSet a ∧ D.BSet a ∧ D.BMapOn a a f from ⟨ha,ha,hf⟩)
  · simpa [memF,eval,ambientMember,put,A,Z] using hz
  · have hm : ∃ x y, D.BMapOn x y G.val := ⟨a,a,hf⟩
    have hm' : ∃ x y, D.BMapOn x y ((put (put (put ρ 0 A) 1 Z) 2 G) 2).val := by
      simpa [put] using hm
    apply (D.reference_injective _ _ _ (by decide) hm').2
    simpa [put,G] using hinj
  · simp (disch := omega) only [allF,negF,eval_neg,eval,D.reference_edge,put_here,put_elsewhere,
      ite_false,ite_true]
    exact fun x => hmiss x.val

/-- Only the reconstruction/category sentence remains outside this ambient
axiom family. In particular comprehension here is lexical, not restricted
to formulas with a single type for a shadowed name. -/
inductive AmbientAxiom : NFUFormula → Prop where
  | ext : AmbientAxiom extensionality
  | sethood : AmbientAxiom membershipSethood
  | infinity : AmbientAxiom infinity
  | choice : AmbientAxiom choice
  | comprehension (φ : NFUFormula) (h : ∃ τ, LexStrat τ φ) : AmbientAxiom (comprehension φ)

theorem reference_ambient_axioms (h : D.SatisfiesNFU) :
    Syntactic.Models D.ambientMember D.ambientSet AmbientAxiom := by
  intro p hp ρ
  cases hp with
  | ext => exact D.reference_extensionality ρ
  | sethood => exact D.reference_member_sethood ρ
  | infinity => exact D.reference_infinity h.infinity ρ
  | choice => exact D.reference_choice h.choice ρ
  | comprehension φ hφ => exact D.reference_comprehension φ hφ ρ

theorem ambient_syntactic_consistency (h : D.SatisfiesNFU) : Syntactic.Con AmbientAxiom :=
  Syntactic.consistent_of_model D.ambientMember D.ambientSet ⟨D.M.empty,D.empty_in⟩
    (D.reference_ambient_axioms h)

end Holmes.RankData
