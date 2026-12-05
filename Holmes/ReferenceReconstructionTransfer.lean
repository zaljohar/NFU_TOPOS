import Holmes.ReferenceCategoryTransfer

/-! Exact reconstruction, recovery and large-set clauses on the actual
ambient carrier. This extends the earlier same-witness semantic theorem
with satisfaction of the independent first-order sentence. -/
namespace Holmes.RankData
open Holmes.ReferenceTargetSyntax
open Holmes.ModelTheory.ZCSourceSyntax.Relational
universe u
variable {U : Type u} (D : RankData U)

def AEndo (i s sall : D.A) : Prop :=
  D.BSet i.val ∧
  (∀ u : D.A, D.Bmem u.val i.val ↔ ∃ x : D.A, u.val = D.Bsingle x.val) ∧
  D.AmbientMap i sall s ∧
  (∀ x y z : D.A, D.AEdge s x z ∧ D.AEdge s y z → x = y) ∧
  (∀ a c : D.A, D.BSet a.val →
    (∃ u : D.A, u.val = D.Bsingle a.val ∧ D.AEdge s u c) →
    ∀ y : D.A, D.Bmem y.val c.val ↔ ∃ x : D.A,
      D.Bmem x.val a.val ∧ ∃ u : D.A, u.val = D.Bsingle x.val ∧ D.AEdge s u y)

theorem reference_endo (ρ : Val D.A) (i s sall n : Nat)
    (hi : i < n) (hs : s < n) (ha : sall < n) :
    D.RefEval ρ (Endo i s sall n) ↔ D.AEndo (ρ i) (ρ s) (ρ sall) := by
  simp (disch := omega) only [Endo,AEndo,AEdge,Injective,allF,exF,andF,impF,iffF,eqF,memF,setF,
    eval_ex,eval_conj,eval_iff,D.reference_single,D.reference_mapOn,D.reference_edge,
    eval,ambientMember,ambientSet,put_here,put_elsewhere]
  constructor
  · rintro ⟨hI,hSingle,hMap,hInj,hDirect⟩
    exact ⟨hI,hSingle,hMap,hInj,fun a c ha => hDirect a ha c⟩
  · rintro ⟨hI,hSingle,hMap,hInj,hDirect⟩
    exact ⟨hI,hSingle,hMap,hInj,fun a ha c => hDirect a c ha⟩

theorem aendo_of_witness {i s sall : D.A} (h : D.EndomorphismWitness i.val s.val)
    (ha : sall.val = D.allSets) : D.AEndo i s sall := by
  have hsets : D.BSet D.allSets := D.object_set D.allSets_obj
  have hsa : D.BSet sall.val := by simpa only [ha] using hsets
  refine ⟨h.1,?_,⟨h.1,hsa,?_⟩,?_,?_⟩
  · intro u
    exact (h.2.1 u.val).trans ⟨fun ⟨x,hx,he⟩ => ⟨⟨x,hx⟩,he⟩,
      fun ⟨x,he⟩ => ⟨x.val,x.property,he⟩⟩
  · rw [ha]; exact h.2.2.1
  · rintro x y z ⟨hx,hy⟩
    exact Subtype.ext (h.2.2.2.1 x.val y.val z.val hx hy)
  · intro a c ha' hsingle y
    obtain ⟨u,hu,he⟩ := hsingle
    have hc : D.BEdge s.val (D.Bsingle a.val) c.val := hu ▸ he
    rw [h.2.2.2.2 a.val c.val ha' hc y.val]
    constructor
    · rintro ⟨x,hx,he⟩
      let X : D.A := ⟨x,D.bmem_in hx⟩
      exact ⟨X,hx,D.ambientUPair X X,rfl,he⟩
    · rintro ⟨x,hx,u,hu,he⟩
      exact ⟨x.val,hx,hu ▸ he⟩

def ALargeSets (s o sall v : D.A) : Prop :=
  (D.BSet o.val ∧ ∀ a : D.A, D.Bmem a.val o.val ↔ D.AObj s a) ∧
  (D.BSet sall.val ∧ ∀ x : D.A, D.Bmem x.val sall.val ↔ D.BSet x.val) ∧
  (D.BSet v.val ∧ ∀ x : D.A, D.Bmem x.val v.val) ∧
  D.AObj s o ∧ D.Bmem o.val o.val ∧ D.AObj s sall ∧ D.Bmem sall.val o.val ∧
  (∀ a : D.A, D.BSet a.val ∧ (∀ x : D.A, D.Bmem x.val a.val → D.BSet x.val) → D.AObj s a) ∧
  (∀ a x : D.A, a.val = D.Bsingle x.val → D.AObj s a) ∧
  (∀ a b : D.A, D.AObj s a ∧ D.BSet b.val ∧ (∀ x : D.A, D.Bmem x.val b.val → D.Bmem x.val a.val) → D.AObj s b) ∧
  ¬ D.AObj s v ∧ ∀ x : D.A, D.Bmem x.val v.val ↔ ∃ a : D.A, D.Bmem a.val o.val ∧ D.Bmem x.val a.val

theorem reference_large (ρ : Val D.A) (s o sall v n : Nat)
    (hs : s < n) (ho : o < n) (ha : sall < n) (hv : v < n) :
    D.RefEval ρ (LargeSets s o sall v n) ↔ D.ALargeSets (ρ s) (ρ o) (ρ sall) (ρ v) := by
  simp (disch := omega) only [LargeSets,ALargeSets,AllObjects,AllSets,Universal,ReferenceTargetSyntax.Sub,
    allF,exF,andF,impF,iffF,negF,memF,setF,eval_conj,eval_ex,eval_iff,eval_neg,
    D.reference_obj_raw,D.reference_single,eval,ambientMember,ambientSet,put_here,put_elsewhere]

theorem alarge_of_witness {s o sall v : D.A} (hs : D.CoordinateWitness s)
    (h : D.ReferenceLargeSets s.val o.val sall.val v.val) : D.ALargeSets s o sall v := by
  have obj (a : D.A) : D.AObj s a ↔ D.RangeObject s.val a.val := by
    exact (D.aobj_iff hs a).trans (D.rangeObject_correct hs a.val).symm
  refine ⟨⟨h.O_set,fun a => (h.O_spec a.val).trans (obj a).symm⟩,
    ⟨h.Sall_set,fun x => h.Sall_spec x.val⟩,⟨h.V_set,fun x => (h.V_spec x.val).2 x.property⟩,
    (obj o).2 h.O_obj,h.O_self,(obj sall).2 h.Sall_obj,h.Sall_in_O,?_,?_,?_,?_,?_⟩
  · rintro a ⟨ha,hsub⟩
    exact (obj a).2 (h.sets_of_sets a.val ha (fun x hx => hsub ⟨x,D.bmem_in hx⟩ hx))
  · intro a x he
    apply (obj a).2
    rw [he]
    exact h.singleton_obj x.val x.property
  · rintro a b ⟨ha,hb,hsub⟩
    exact (obj b).2 (h.subset_saturated a.val b.val ((obj a).1 ha) hb
      (fun x hx => hsub ⟨x,D.bmem_in hx⟩ hx))
  · intro hv
    exact h.V_not_obj ((obj v).1 hv)
  · intro x
    exact (h.union_O x.val).trans ⟨fun ⟨a,ha,hx⟩ => ⟨⟨a,D.bmem_in ha⟩,ha,hx⟩,
      fun ⟨a,ha,hx⟩ => ⟨a.val,ha,hx⟩⟩

/-- Original candidate reconstruction sentence, now with a proof body
using the same S in all components. The strengthened reference family in
ExactTargetV1 adds the separately requested reconstructed operations. -/
theorem reference_reconstruction_sentence (H : D.SatisfiesETCS) (ρ : Val D.A) :
    D.RefEval ρ reconstructionSentence := by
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
  simp only [reconstructionSentence,exF,andF,eval_ex,eval_conj]
  refine ⟨i,s,e,o,a,v,?_,?_,?_,?_⟩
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

end Holmes.RankData

namespace Holmes.Syntactic
open Holmes.ModelTheory

theorem candidate_relative_consistency_with_filter
    (hc : Con SourceTheory) (Flt : TruthFilter (List (Demand SkolemSymbol)))
    (tails : ∀ d, Flt.large (fun ds => d ∈ ds)) : Con FrozenTargetCandidate := by
  obtain ⟨W,D,_,hnfu,hetcs,_⟩ := reconstructed_from_source_con hc Flt tails
  exact candidate_consistency_of_reconstruction D hnfu (D.reference_reconstruction_sentence hetcs)

end Holmes.Syntactic
