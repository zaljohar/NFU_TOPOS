import Holmes.ModelAssembly

/-! Reference-level bridge on the ACTUAL NFU carrier. The reference object
    predicate is the range of the very same Endomorphism witness, not a
    second independently designated object collection. -/
namespace Holmes.RankData
universe u
variable {U : Type u} (D : RankData U)

abbrev Ambient := {x : U // D.In x}

def ambientMember (a b : D.Ambient) : Prop := D.Bmem a.val b.val
def ambientSet (a : D.Ambient) : Prop := D.BSet a.val

def ambientEval (D : RankData U) (ρ : Val D.Ambient) : NFUFormula → Prop
  | .eq i j => ρ i = ρ j
  | .mem i j => D.ambientMember (ρ i) (ρ j)
  | .set i => D.ambientSet (ρ i)
  | .bot => False
  | .imp p q => ambientEval D ρ p → ambientEval D ρ q
  | .all i p => ∀ x : D.Ambient, ambientEval D (put ρ i x) p

theorem ambient_eval_correct (φ : NFUFormula) (ρ : Val D.Ambient) :
    D.ambientEval ρ φ ↔ D.nfuEval (fun i => (ρ i).val) φ := by
  induction φ generalizing ρ with
  | eq i j => exact ⟨congrArg Subtype.val,Subtype.ext⟩
  | mem | set | bot => rfl
  | imp p q hp hq => exact imp_congr (hp ρ) (hq ρ)
  | all i p ih =>
    constructor
    · intro h x hx
      have he := (ih (put ρ i ⟨x,hx⟩)).1 (h ⟨x,hx⟩)
      rw [ModelTheory.map_put] at he
      exact he
    · intro h x
      apply (ih (put ρ i x)).2
      rw [ModelTheory.map_put]
      exact h x.val x.property

theorem ambient_comprehension (φ : NFUFormula) (hφ : φ.HasStratification)
    (ρ : Val D.Ambient) : ∃ a : D.Ambient, D.ambientSet a ∧
      ∀ x, D.ambientMember x a ↔ D.ambientEval (put ρ 0 x) φ := by
  obtain ⟨a,ha,hs,hm⟩ := D.nfu_comprehension φ hφ (fun i => (ρ i).val)
  refine ⟨⟨a,ha⟩,hs,fun x => ?_⟩
  change D.Bmem x.val a ↔ D.ambientEval (put ρ 0 x) φ
  rw [hm,(D.ambient_eval_correct φ _),ModelTheory.map_put]
  exact ⟨And.right,fun h => ⟨x.property,h⟩⟩

def RangeObject (S a : U) : Prop := ∃ x, D.In x ∧ D.BEdge S (D.Bsingle x) a

theorem rangeObject_correct {S : U}
    (edges : ∀ u y, D.BEdge S u y ↔ ∃ x, D.In x ∧ u = D.Bsingle x ∧ y = D.j x)
    (a : U) : D.RangeObject S a ↔ D.H a := by
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨y,hy,_,he⟩ := (edges _ _).1 h
    exact ⟨y,hy,he⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,hx,(edges _ _).2 ⟨x,hx,rfl,rfl⟩⟩

/-- Reference-level large-set requirements, independently using the range
    predicate of S. This is not yet an encoded first-order sentence. -/
structure ReferenceLargeSets (S O Sall V : U) : Prop where
  O_set : D.BSet O
  Sall_set : D.BSet Sall
  V_set : D.BSet V
  O_spec : ∀ x, D.Bmem x O ↔ D.RangeObject S x
  Sall_spec : ∀ x, D.Bmem x Sall ↔ D.BSet x
  V_spec : ∀ x, D.Bmem x V ↔ D.In x
  O_obj : D.RangeObject S O
  O_self : D.Bmem O O
  Sall_obj : D.RangeObject S Sall
  Sall_in_O : D.Bmem Sall O
  sets_of_sets : ∀ a, D.BSet a → (∀ x, D.Bmem x a → D.BSet x) → D.RangeObject S a
  singleton_obj : ∀ x, D.In x → D.RangeObject S (D.Bsingle x)
  subset_saturated : ∀ a b, D.RangeObject S a → D.BSet b →
    (∀ x, D.Bmem x b → D.Bmem x a) → D.RangeObject S b
  V_not_obj : ¬ D.RangeObject S V
  union_O : ∀ x, D.Bmem x V ↔ ∃ a, D.Bmem a O ∧ D.Bmem x a

theorem reference_largeSets_from_edges {S : U}
    (edges : ∀ u y, D.BEdge S u y ↔ ∃ x, D.In x ∧ u = D.Bsingle x ∧ y = D.j x) :
    D.ReferenceLargeSets S D.O D.allSets D.V := by
  have range := D.rangeObject_correct edges
  have set_of_obj {a : U} (h : D.H a) : D.BSet a := by
    obtain ⟨x,hx,rfl⟩ := h
    exact D.rep_set (fun y hy => D.transitive y x hy hx)
  refine ⟨set_of_obj D.O_obj,set_of_obj D.allSets_obj,((D.V_spec D.M.empty).2 D.empty_in).2,
    fun x => (D.O_spec x).trans (range x).symm,D.allSets_spec,D.V_spec,
    (range _).2 D.O_obj,D.O_self,(range _).2 D.allSets_obj,
    (D.O_spec _).2 D.allSets_obj,?_,?_,?_,fun h => D.V_not_obj ((range _).1 h),
    fun x => (D.union_O x).symm⟩
  · intro a ha hs
    exact (range _).2 (D.every_set_of_sets ha hs)
  · intro x hx
    exact (range _).2 (D.all_singletons hx)
  · intro a b ha hb hsub
    exact (range _).2 (D.subset_saturation ((range _).1 ha) hb hsub)

/-- Both the membership graph and large-set properties use one witness S. -/
theorem same_witness_reference : ∃ I S r, D.EndomorphismWitness I S ∧
    D.BSet r ∧ (∀ z, D.Bmem z r ↔ ∃ x y, D.In x ∧ D.In y ∧
      (∃ image, D.BEdge S (D.Bsingle y) image ∧ D.Bmem x image) ∧ z = D.Bpair x y) ∧
    D.ReferenceLargeSets S D.O D.allSets D.V := by
  obtain ⟨I,S,hS,edges⟩ := D.endomorphism_axiom_with_coordinates
  obtain ⟨r,hr,hrSpec⟩ := D.recovered_membership_graph
  have recoverAt (x y : U) (hy : D.In y) : D.M.E x y ↔
      ∃ image, D.BEdge S (D.Bsingle y) image ∧ D.Bmem x image := by
    constructor
    · intro h
      exact ⟨D.j y,(edges _ _).2 ⟨y,hy,rfl,rfl⟩,(D.recover hy x).2 h⟩
    · rintro ⟨image,himage,hmem⟩
      obtain ⟨z,hz,he,rfl⟩ := (edges _ _).1 himage
      have hsingle := D.j_inj he
      change D.M.single y = D.M.single z at hsingle
      have hmem' := (D.M.mem_single y y).2 rfl
      rw [hsingle] at hmem'
      have hyz := (D.M.mem_single y z).1 hmem'
      subst z
      exact (D.recover hy x).1 hmem
  refine ⟨I,S,r,hS,hr,?_,D.reference_largeSets_from_edges edges⟩
  intro z
  rw [hrSpec]
  constructor
  · rintro ⟨x,y,hx,hy,h,he⟩
    exact ⟨x,y,hx,hy,(recoverAt x y hy).1 h,he⟩
  · rintro ⟨x,y,hx,hy,h,he⟩
    exact ⟨x,y,hx,hy,(recoverAt x y hy).2 h,he⟩

end Holmes.RankData
