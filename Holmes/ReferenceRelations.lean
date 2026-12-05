import Holmes.CompletenessAssembly

/-! Bridge from the independently written first-order formulas to predicates
on *ambient set codes*. All arrows are clean NFU graph codes, not external
functions. This file is an uncompiled continuation. -/
namespace Holmes.RankData
open Holmes.ReferenceTargetSyntax
open Holmes.ModelTheory.ZCSourceSyntax.Relational
universe u
variable {U : Type u} (D : RankData U)

abbrev A := D.Ambient

def AObj (s a : D.A) : Prop := D.BSet a.val ∧ D.RangeObject s.val a.val

def AHom (s a b f : D.A) : Prop := D.AObj s a ∧ D.AObj s b ∧ D.AmbientMap a b f

def AEdge (f x y : D.A) : Prop := D.BEdge f.val x.val y.val

def AComp (f g h : D.A) : Prop := ∀ x z : D.A,
  D.AEdge h x z ↔ ∃ y : D.A, D.AEdge f x y ∧ D.AEdge g y z

def AComm (f g k l : D.A) : Prop := ∀ x z : D.A,
  (∃ y : D.A, D.AEdge f x y ∧ D.AEdge g y z) ↔
  (∃ y : D.A, D.AEdge k x y ∧ D.AEdge l y z)

def AId (a f : D.A) : Prop := ∀ x y : D.A,
  D.AEdge f x y ↔ D.Bmem x.val a.val ∧ x = y

theorem reference_obj_raw (ρ : Val D.A) (s a n : Nat) (hs : s < n) (ha : a < n) :
    D.RefEval ρ (Obj s a n) ↔ D.AObj (ρ s) (ρ a) := by
  have aux : D.RefEval ρ (Obj s a n) ↔ D.BSet (ρ a).val ∧
      ∃ x w : D.A, w.val = D.Bsingle x.val ∧ D.BEdge (ρ s).val w.val (ρ a).val := by
    simp (disch := omega) only [Obj, andF, exF, setF, eval_conj, eval_ex,
      D.reference_single, D.reference_edge, eval, put_here, put_elsewhere, ambientSet]
  rw [aux]
  constructor
  · rintro ⟨h,x,w,hw,he⟩
    exact ⟨h,x.val,x.property,hw ▸ he⟩
  · rintro ⟨h,x,hx,he⟩
    let X : D.A := ⟨x,hx⟩
    exact ⟨h,X,D.ambientUPair X X,rfl,he⟩

theorem reference_hom_raw (ρ : Val D.A) (s a b f n : Nat)
    (hs : s < n) (ha : a < n) (hb : b < n) (hf : f < n) :
    D.RefEval ρ (Hom s a b f n) ↔ D.AHom (ρ s) (ρ a) (ρ b) (ρ f) := by
  simp only [Hom,andF,eval_conj,D.reference_obj_raw _ _ _ _ hs ha,
    D.reference_obj_raw _ _ _ _ hs hb,D.reference_mapOn _ _ _ _ _ ha hb hf,AHom]

theorem reference_comp (ρ : Val D.A) (f g h n : Nat)
    (hf : f < n) (hg : g < n) (hh : h < n) :
    D.RefEval ρ (Comp f g h n) ↔ D.AComp (ρ f) (ρ g) (ρ h) := by
  simp (disch := omega) only [Comp,CompEdge,AComp,AEdge,allF,exF,andF,iffF,
    eval_iff,eval_ex,eval_conj,D.reference_edge,eval,put_here,put_elsewhere]

theorem reference_comm (ρ : Val D.A) (f g k l n : Nat)
    (hf : f < n) (hg : g < n) (hk : k < n) (hl : l < n) :
    D.RefEval ρ (Comm f g k l n) ↔ D.AComm (ρ f) (ρ g) (ρ k) (ρ l) := by
  simp (disch := omega) only [Comm,CompEdge,AComm,AEdge,allF,exF,andF,iffF,
    eval_iff,eval_ex,eval_conj,D.reference_edge,eval,put_here,put_elsewhere]

theorem reference_id (ρ : Val D.A) (a f n : Nat) (ha : a < n) (hf : f < n) :
    D.RefEval ρ (Id a f n) ↔ D.AId (ρ a) (ρ f) := by
  simp (disch := omega) only [ReferenceTargetSyntax.Id,AId,AEdge,allF,andF,iffF,memF,eqF,eval_iff,
    eval_conj,D.reference_edge,eval,put_here,put_elsewhere,ambientMember]

/-- One fixed S is used to identify all reference object/hom predicates. -/
def CoordinateWitness (s : D.A) : Prop := ∀ u y,
  D.BEdge s.val u y ↔ ∃ x, D.In x ∧ u = D.Bsingle x ∧ y = D.j x

theorem aobj_iff {s : D.A} (hs : D.CoordinateWitness s) (a : D.A) :
    D.AObj s a ↔ D.H a.val := by
  rw [AObj,D.rangeObject_correct hs]
  exact ⟨And.right,fun h => ⟨D.object_set h,h⟩⟩

theorem ahom_iff {s : D.A} (hs : D.CoordinateWitness s) (a b f : D.A) :
    D.AHom s a b f ↔ D.H a.val ∧ D.H b.val ∧ D.BMapOn a.val b.val f.val := by
  rw [AHom,D.aobj_iff hs,D.aobj_iff hs,AmbientMap]
  exact ⟨fun ⟨ha,hb,_,_,hf⟩ => ⟨ha,hb,hf⟩,
    fun ⟨ha,hb,hf⟩ => ⟨ha,hb,D.object_set ha,D.object_set hb,hf⟩⟩

theorem rank_object (a : D.RankObj) : D.H (D.ambientOfRank a).val :=
  ⟨a.val,a.property,rfl⟩

theorem aobj_rank {s : D.A} (hs : D.CoordinateWitness s) (a : D.RankObj) :
    D.AObj s (D.ambientOfRank a) := (D.aobj_iff hs _).2 (D.rank_object a)

theorem ahom_code {s : D.A} (hs : D.CoordinateWitness s) {a b : D.RankObj} (f : D.BHom a b) :
    D.AHom s (D.ambientOfRank a) (D.ambientOfRank b) (D.ambientOfHom f) :=
  (D.ahom_iff hs _ _ _).2 ⟨D.rank_object a,D.rank_object b,f.valid⟩

theorem aobj_exists_rank {s a : D.A} (hs : D.CoordinateWitness s) (ha : D.AObj s a) :
    ∃ x : D.RankObj, D.ambientOfRank x = a :=
  D.ambientOfRank_surjective ((D.aobj_iff hs _).1 ha)

theorem ahom_exists_code {s g : D.A} (hs : D.CoordinateWitness s) {a b : D.RankObj}
    (hg : D.AHom s (D.ambientOfRank a) (D.ambientOfRank b) g) :
    ∃ f : D.BHom a b, D.ambientOfHom f = g :=
  D.ambientOfHom_surjective ((D.ahom_iff hs _ _ _).1 hg).2.2

theorem ahom_dom {s a b f : D.A} (h : D.AHom s a b f) : D.AObj s a := h.1
theorem ahom_cod {s a b f : D.A} (h : D.AHom s a b f) : D.AObj s b := h.2.1

theorem acomp_code {a b c : D.RankObj} (f : D.BHom a b) (g : D.BHom b c) (h : D.BHom a c) :
    D.AComp (D.ambientOfHom f) (D.ambientOfHom g) (D.ambientOfHom h) ↔ D.Bcompose f g = h :=
  D.comp_edges_iff f g h

theorem acomm_code {a b c d : D.RankObj} (f : D.BHom a b) (g : D.BHom b d)
    (k : D.BHom a c) (l : D.BHom c d) :
    D.AComm (D.ambientOfHom f) (D.ambientOfHom g) (D.ambientOfHom k) (D.ambientOfHom l) ↔
      D.Bcompose f g = D.Bcompose k l := by
  constructor
  · intro h
    apply (D.acomp_code f g (D.Bcompose k l)).1
    intro x z
    exact ((D.acomp_code k l (D.Bcompose k l)).2 rfl x z).trans (h x z).symm
  · intro h x z
    have h₁ := (D.acomp_code f g (D.Bcompose f g)).2 rfl x z
    have h₂ := (D.acomp_code k l (D.Bcompose k l)).2 rfl x z
    rw [h] at h₁
    exact h₁.symm.trans h₂

theorem aid_code (a : D.RankObj) (f : D.BHom a a) :
    D.AId (D.ambientOfRank a) (D.ambientOfHom f) ↔ f = D.Bidentity a := D.id_edges_iff a f

/-- Quantifier transport for all actual object and arrow codes. Useful for
universal properties where the competing arrows are arbitrary ambient sets. -/
theorem forall_aobj {s : D.A} (hs : D.CoordinateWitness s) (P : D.A → Prop) :
    (∀ a, D.AObj s a → P a) ↔ ∀ a : D.RankObj, P (D.ambientOfRank a) := by
  constructor
  · intro h a; exact h _ (D.aobj_rank hs a)
  · intro h a ha
    obtain ⟨a,rfl⟩ := D.aobj_exists_rank hs ha
    exact h a

theorem exists_aobj {s : D.A} (hs : D.CoordinateWitness s) (P : D.A → Prop) :
    (∃ a, D.AObj s a ∧ P a) ↔ ∃ a : D.RankObj, P (D.ambientOfRank a) := by
  constructor
  · rintro ⟨a,ha,hp⟩
    obtain ⟨a,rfl⟩ := D.aobj_exists_rank hs ha
    exact ⟨a,hp⟩
  · rintro ⟨a,h⟩; exact ⟨_,D.aobj_rank hs a,h⟩

theorem forall_ahom {s : D.A} (hs : D.CoordinateWitness s) (a b : D.RankObj) (P : D.A → Prop) :
    (∀ g, D.AHom s (D.ambientOfRank a) (D.ambientOfRank b) g → P g) ↔
    ∀ f : D.BHom a b, P (D.ambientOfHom f) := by
  constructor
  · intro h f; exact h _ (D.ahom_code hs f)
  · intro h g hg
    obtain ⟨f,rfl⟩ := D.ahom_exists_code hs hg
    exact h f

theorem exists_ahom {s : D.A} (hs : D.CoordinateWitness s) (a b : D.RankObj) (P : D.A → Prop) :
    (∃ g, D.AHom s (D.ambientOfRank a) (D.ambientOfRank b) g ∧ P g) ↔
    ∃ f : D.BHom a b, P (D.ambientOfHom f) := by
  constructor
  · rintro ⟨g,hg,hp⟩
    obtain ⟨f,rfl⟩ := D.ahom_exists_code hs hg
    exact ⟨f,hp⟩
  · rintro ⟨f,h⟩; exact ⟨_,D.ahom_code hs f,h⟩

end Holmes.RankData
