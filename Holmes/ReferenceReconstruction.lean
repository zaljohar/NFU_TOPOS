import Holmes.ReferenceAmbientAxioms

/-! Reconstruction adequacy on the actual ambient carrier. The supplied S
is not changed between Endomorphism, membership recovery and object tests. -/
namespace Holmes.RankData
open Holmes.ReferenceTargetSyntax
open Holmes.ModelTheory.ZCSourceSyntax.Relational
universe u
variable {U : Type u} (D : RankData U)

theorem single_injective {x y : U} (hx : D.In x) (hy : D.In y)
    (h : D.Bsingle x = D.Bsingle y) : x = y := by
  have hm := (D.b_upair_spec hx hx).2 x
  have he : D.Bmem x (D.Bsingle x) := hm.2 (Or.inl rfl)
  rw [h] at he
  exact (((D.b_upair_spec hy hy).2 x).1 he).elim id id

/-- The same witness and exact edge statement are retained all the way to
reference syntax. This is stronger than merely knowing there exists some
endomorphism and some unrelated recovered graph. -/
theorem same_witness_reference_full : ∃ I S r, D.EndomorphismWitness I S ∧
    (∀ u y, D.BEdge S u y ↔ ∃ x, D.In x ∧ u = D.Bsingle x ∧ y = D.j x) ∧
    D.BSet r ∧ (∀ z, D.Bmem z r ↔ ∃ x y, D.In x ∧ D.In y ∧
      (∃ image, D.BEdge S (D.Bsingle y) image ∧ D.Bmem x image) ∧ z = D.Bpair x y) ∧
    D.ReferenceLargeSets S D.O D.allSets D.V := by
  obtain ⟨I,S,hS,edges⟩ := D.endomorphism_axiom_with_coordinates
  obtain ⟨r,hr,hrSpec⟩ := D.recovered_membership_graph
  have recoverAt (x y : U) (hy : D.In y) : D.M.E x y ↔
      ∃ image, D.BEdge S (D.Bsingle y) image ∧ D.Bmem x image := by
    constructor
    · intro he
      exact ⟨D.j y,(edges _ _).2 ⟨y,hy,rfl,rfl⟩,(D.recover hy x).2 he⟩
    · rintro ⟨image,hi,hx⟩
      obtain ⟨w,hw,he,rfl⟩ := (edges _ _).1 hi
      have h := D.single_injective hy hw he
      subst w
      exact (D.recover hy x).1 hx
  refine ⟨I,S,r,hS,edges,hr,?_,D.reference_largeSets_from_edges edges⟩
  intro z
  rw [hrSpec]
  constructor
  · rintro ⟨x,y,hx,hy,hm,he⟩
    exact ⟨x,y,hx,hy,(recoverAt x y hy).1 hm,he⟩
  · rintro ⟨x,y,hx,hy,hm,he⟩
    exact ⟨x,y,hx,hy,(recoverAt x y hy).2 hm,he⟩

theorem reference_recMem (ρ : Val D.Ambient) (s x y n : Nat)
    (hs : s < n) (hx : x < n) (hy : y < n) (hm : ∃ a b, D.BMapOn a b (ρ s).val) :
    D.RefEval ρ (RecMem s x y n) ↔
      ∃ image, D.BEdge (ρ s).val (D.Bsingle (ρ y).val) image ∧ D.Bmem (ρ x).val image := by
  obtain ⟨a,b,hmap⟩ := hm
  have he : D.RefEval ρ (RecMem s x y n) ↔ ∃ u c : D.Ambient,
      u.val = D.Bsingle (ρ y).val ∧ D.BEdge (ρ s).val u.val c.val ∧ D.Bmem (ρ x).val c.val := by
    simp (disch := omega) only [RecMem,exF,andF,memF,eval_ex,eval_conj,eval,
      D.reference_single,D.reference_edge,put_here,put_elsewhere,ambientMember]
  rw [he]
  constructor
  · rintro ⟨u,c,hu,he,hx'⟩
    exact ⟨c.val,hu ▸ he,hx'⟩
  · rintro ⟨c,he,hx'⟩
    exact ⟨D.ambientUPair (ρ y) (ρ y),⟨c,(BMapOn.edge_in D hmap he).2⟩,rfl,he,hx'⟩

/-- Recovery graph sentence has precisely its intended pairs as members. -/
theorem reference_recoveryGraph (ρ : Val D.Ambient) (s e n : Nat)
    (hs : s < n) (he : e < n) (hm : ∃ a b, D.BMapOn a b (ρ s).val)
    (hset : D.BSet (ρ e).val)
    (hgraph : ∀ z, D.Bmem z (ρ e).val ↔ ∃ x y, D.In x ∧ D.In y ∧
      (∃ image, D.BEdge (ρ s).val (D.Bsingle y) image ∧ D.Bmem x image) ∧ z = D.Bpair x y) :
    D.RefEval ρ (RecoveryGraph s e n) := by
  have hspec (z : D.Ambient) : D.Bmem z.val (ρ e).val ↔ ∃ x y : D.Ambient,
      z.val = D.Bpair x.val y.val ∧
      ∃ image, D.BEdge (ρ s).val (D.Bsingle y.val) image ∧ D.Bmem x.val image := by
    rw [hgraph]
    constructor
    · rintro ⟨x,y,hx,hy,h,eq⟩; exact ⟨⟨x,hx⟩,⟨y,hy⟩,eq,h⟩
    · rintro ⟨x,y,eq,h⟩; exact ⟨x.val,y.val,x.property,y.property,h,eq⟩
  simp only [RecoveryGraph,andF,eval_conj]
  refine ⟨hset,?_⟩
  intro z
  change D.RefEval (put ρ n z) (iff (.mem n e)
    (ex (n+1) (ex (n+2) (conj (Pair (n+1) (n+2) n (n+3))
      (RecMem s (n+1) (n+2) (n+3))))))
  simp only [RefEval,eval_iff]
  have aux (x y : D.Ambient) :
      D.RefEval (put (put (put ρ n z) (n+1) x) (n+2) y)
        (conj (Pair (n+1) (n+2) n (n+3)) (RecMem s (n+1) (n+2) (n+3))) ↔
      z.val = D.Bpair x.val y.val ∧
        ∃ image, D.BEdge (ρ s).val (D.Bsingle y.val) image ∧ D.Bmem x.val image := by
    simp only [RefEval,eval_conj]
    change D.RefEval _ (Pair (n+1) (n+2) n (n+3)) ∧ D.RefEval _ (RecMem s (n+1) (n+2) (n+3)) ↔ _
    rw [D.reference_pair _ _ _ _ _ (by omega) (by omega) (by omega)]
    have hm' : ∃ a b, D.BMapOn a b ((put (put (put ρ n z) (n+1) x) (n+2) y) s).val := by
      simpa (disch := omega) only [put_here,put_elsewhere] using hm
    rw [D.reference_recMem _ _ _ _ _ (by omega) (by omega) (by omega) hm']
    simp (disch := omega) only [put_here,put_elsewhere,Subtype.ext_iff,ambientPair,ambientUPair,Bpair,Bsingle]
  simpa (disch := omega) only [RefEval,eval_ex,aux,eval,put_here,put_elsewhere,ambientMember] using hspec z

end Holmes.RankData
