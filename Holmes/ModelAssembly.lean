import Holmes.SourceLaws

/-! Composition of the semantic source-model construction. The remaining
    syntactic ZFC and exact rank-formation inputs are not hidden here. -/
namespace Holmes.ModelTheory
noncomputable section
universe u v

section Pullback
variable {A : Type u} {B : Type v} (M : Recovered B) (f : A → B)
variable (inj : ∀ {a b}, f a = f b → a = b)
variable (surj : ∀ b, ∃ a, f a = b)

def back (b : B) : A := Classical.choose (surj b)
theorem back_spec (b : B) : f (back f surj b) = b := Classical.choose_spec (surj b)

include inj in
def pullbackRecovered : Recovered A := by
  let E (a b : A) := M.E (f a) (f b)
  let e := back f surj M.empty
  let p (a b : A) := back f surj (M.upair (f a) (f b))
  let u (a : A) := back f surj (M.union (f a))
  let w (a : A) := back f surj (M.power (f a))
  have hp (a b : A) : f (p a b) = M.upair (f a) (f b) := back_spec f surj _
  have hpair (a b : A) : f (p (p a a) (p a b)) = M.pair (f a) (f b) := by
    rw [hp,hp,hp]
    rfl
  have wit : HasExistentialWitnesses f M.E M.pair := by
    intro φ i ρ h
    obtain ⟨b,hb⟩ := h
    exact ⟨back f surj b,by simpa only [back_spec f surj] using hb⟩
  refine ⟨E,e,p,u,w,?_,?_,?_,?_,?_,?_⟩
  · intro a b h
    apply inj
    apply M.ext
    intro x
    obtain ⟨z,rfl⟩ := surj x
    exact h z
  · intro a
    change ¬ M.E (f a) (f e)
    rw [show f e = M.empty from back_spec f surj _]
    exact M.mem_empty _
  · intro x a b
    change M.E (f x) (f (p a b)) ↔ x = a ∨ x = b
    rw [hp,M.mem_upair]
    exact ⟨fun h => h.elim (fun h => Or.inl (inj h)) (fun h => Or.inr (inj h)),
      fun h => h.elim (fun h => Or.inl (congrArg f h)) (fun h => Or.inr (congrArg f h))⟩
  · intro x a
    change M.E (f x) (f (u a)) ↔ ∃ b, M.E (f b) (f a) ∧ M.E (f x) (f b)
    rw [show f (u a) = M.union (f a) from back_spec f surj _, M.mem_union]
    constructor
    · rintro ⟨b,hb,hx⟩
      exact ⟨back f surj b,by simpa only [back_spec f surj] using hb,by simpa only [back_spec f surj] using hx⟩
    · rintro ⟨b,hb,hx⟩
      exact ⟨f b,hb,hx⟩
  · intro x a
    change M.E (f x) (f (w a)) ↔ ∀ y, M.E (f y) (f x) → M.E (f y) (f a)
    rw [show f (w a) = M.power (f a) from back_spec f surj _, M.mem_power]
    constructor
    · exact fun h y hy => h (f y) hy
    · intro h y hy
      obtain ⟨z,rfl⟩ := surj y
      exact h z hy
  · intro a φ ρ
    obtain ⟨b,hb⟩ := M.separation (f a) (φ.map f) (fun j => f (ρ j))
    refine ⟨back f surj b,fun x => ?_⟩
    change M.E (f x) (f (back f surj b)) ↔
      M.E (f x) (f a) ∧ φ.eval E (fun y z => p (p y y) (p y z)) (put ρ 0 x)
    rw [back_spec f surj,hb]
    apply and_congr Iff.rfl
    rw [← map_put]
    exact (elementary_of_witnesses f E M.E _ M.pair inj (fun _ _ => Iff.rfl) hpair wit φ _).symm

theorem pullback_elementary (φ : Formula A) (ρ : Val A) :
    φ.eval (pullbackRecovered M f inj surj).E (pullbackRecovered M f inj surj).pair ρ ↔
      (φ.map f).eval M.E M.pair (fun j => f (ρ j)) := by
  apply elementary_of_witnesses f _ _ _ _ inj
  · exact fun _ _ => Iff.rfl
  · intro x y
    change f (back f surj (M.upair
      (f (back f surj (M.upair (f x) (f x))))
      (f (back f surj (M.upair (f x) (f y)))))) = M.pair (f x) (f y)
    simp only [back_spec,Recovered.pair]
  · intro ψ i σ h
    obtain ⟨y,hy⟩ := h
    exact ⟨back f surj y,by simpa only [back_spec f surj] using hy⟩
end Pullback

namespace SourceLaw
@[simp] theorem rank_map {A : Type u} {B : Type v} (f : A → B) (r : A) :
    (rank r).map f = rank (f r) := rfl
@[simp] theorem inductiveIn_map {A : Type u} {B : Type v} (f : A → B) (r : A) :
    (inductiveIn r).map f = inductiveIn (f r) := rfl
@[simp] theorem choice_map {A : Type u} {B : Type v} (f : A → B) :
    (choice : Formula A).map f = (choice : Formula B) := rfl
@[simp] theorem asymmetric_map {A : Type u} {B : Type v} (f : A → B) :
    (asymmetric : Formula A).map f = (asymmetric : Formula B) := rfl
@[simp] theorem wellOrder_map {A : Type u} {B : Type v} (f : A → B) :
    (wellOrder : Formula A).map f = (wellOrder : Formula B) := rfl
end SourceLaw

section
variable {U : Type u} (M : Recovered U) (seeds : SourceSeeds M)
variable (F : TruthFilter (List (Demand SkolemSymbol)))
variable (tails : ∀ d, F.large (fun ds => d ∈ ds))

abbrev SeedOps : ∀ {n}, SkolemSymbol n → (Fin n → U) → U := chooseSkolem M.E M.pair M.empty

theorem seedOps_laws : SkolemLaws M.E M.pair (SeedOps M) := chosenSkolem_laws M.E M.pair M.empty

def seedConfiguration (ds : List (Demand SkolemSymbol)) : Int → U := Classical.choose
  (finite_demands_satisfiable (SeedOps M) M.E seeds.seed
    (fun r => ClosedRank M r ∧ InductiveIn M r ∧ LimitRankSyntax.Holds M r)
    (fun n => ⟨seeds.rank n,seeds.inductiveSet n,seeds.actualRank n⟩) seeds.increasing ds)

theorem seedConfiguration_spec (ds : List (Demand SkolemSymbol)) :
    (∀ i, ClosedRank M (seedConfiguration M seeds ds i) ∧ InductiveIn M (seedConfiguration M seeds ds i) ∧ LimitRankSyntax.Holds M (seedConfiguration M seeds ds i)) ∧
    ∀ d, d ∈ ds → d.holds (SeedOps M) M.E (seedConfiguration M seeds ds) := Classical.choose_spec
  (finite_demands_satisfiable (SeedOps M) M.E seeds.seed
    (fun r => ClosedRank M r ∧ InductiveIn M r ∧ LimitRankSyntax.Holds M r)
    (fun n => ⟨seeds.rank n,seeds.inductiveSet n,seeds.actualRank n⟩) seeds.increasing ds)

abbrev SQ := TermModel F (SeedOps M) (seedConfiguration M seeds)
abbrev QOps : ∀ {n}, SkolemSymbol n → (Fin n → SQ M seeds F) → SQ M seeds F := modelOp F (SeedOps M) (seedConfiguration M seeds)
abbrev QGen := modelName F (SeedOps M) (seedConfiguration M seeds)
abbrev QRec := recoveredTermModel M F (SeedOps M) (seedConfiguration M seeds) (seedOps_laws M)

theorem qrec_pair : (QRec M seeds F).pair = modelPair F (SeedOps M) (seedConfiguration M seeds) := by
  funext x y
  exact (transfer_kuratowski M F (SeedOps M) (seedConfiguration M seeds) (seedOps_laws M) x y).symm

theorem transfer_ground (φ : Formula Ground) (ρ : Val Ground)
    (h : ∀ ds, coordinateEval (SeedOps M) M.E M.pair (seedConfiguration M seeds) φ ρ ds) :
    (φ.map (cls F (SeedOps M) (seedConfiguration M seeds))).eval
      (QRec M seeds F).E (QRec M seeds F).pair
      (fun j => cls F (SeedOps M) (seedConfiguration M seeds) (ρ j)) := by
  rw [qrec_pair M seeds F]
  exact (los F (SeedOps M) M.E M.pair (seedConfiguration M seeds) (seedOps_laws M) φ ρ).2
    (F.mono (fun ds _ => h ds) F.top)

theorem quotient_rank : ClosedRank (QRec M seeds F) (QGen M seeds F 0) := by
  let t : Ground := .generator 0
  have h := transfer_ground M seeds F (SourceLaw.rank t) (fun _ => t) (by
    intro ds
    change (SourceLaw.rank (seedConfiguration M seeds ds 0)).eval M.E M.pair
      (fun _ => seedConfiguration M seeds ds 0)
    exact (SourceLaw.rank_adequate M _ _).2 ((seedConfiguration_spec M seeds ds).1 0).1)
  exact (SourceLaw.rank_adequate (QRec M seeds F) _ _).1 (by simpa [t,modelName] using h)

theorem quotient_inductive : InductiveIn (QRec M seeds F) (QGen M seeds F 0) := by
  let t : Ground := .generator 0
  have h := transfer_ground M seeds F (SourceLaw.inductiveIn t) (fun _ => t) (by
    intro ds
    change (SourceLaw.inductiveIn (seedConfiguration M seeds ds 0)).eval M.E M.pair
      (fun _ => seedConfiguration M seeds ds 0)
    exact (SourceLaw.inductiveIn_adequate M _ _).2 ((seedConfiguration_spec M seeds ds).1 0).2.1)
  exact (SourceLaw.inductiveIn_adequate (QRec M seeds F) _ _).1 (by simpa [t,modelName] using h)

/-- Transfer the actual represented ordinal/rank history, not only closure. -/
theorem quotient_actualRank : LimitRankSyntax.Holds (QRec M seeds F) (QGen M seeds F 0) := by
  let t : Ground := .generator 0
  have h := transfer_ground M seeds F (LimitRankSyntax.actualLimitRank.map (fun _ => t)) (fun _ => t) (by
    intro ds
    unfold coordinateEval
    rw [Formula.map_comp]
    exact ((seedConfiguration_spec M seeds ds).1 0).2.2)
  unfold LimitRankSyntax.Holds
  rw [Formula.map_comp] at h
  exact h

theorem quotient_choice : HasChoiceSets (QRec M seeds F).E (fun _ => True) := by
  let t : Ground := .generator 0
  have h := transfer_ground M seeds F (SourceLaw.choice : Formula Ground) (fun _ => t) (by
    intro ds
    change (SourceLaw.choice : Formula U).eval M.E M.pair (fun _ => seedConfiguration M seeds ds 0)
    exact (SourceLaw.choice_adequate M _).2 seeds.choice)
  exact (SourceLaw.choice_adequate (QRec M seeds F) _).1 (by simpa using h)

theorem quotient_asymmetry : ∀ x y, (QRec M seeds F).E x y → ¬ (QRec M seeds F).E y x := by
  let t : Ground := .generator 0
  have h := transfer_ground M seeds F (SourceLaw.asymmetric : Formula Ground) (fun _ => t) (by
    intro ds
    change (SourceLaw.asymmetric : Formula U).eval M.E M.pair (fun _ => seedConfiguration M seeds ds 0)
    exact (SourceLaw.asymmetry_adequate M _).2 seeds.asymmetry)
  exact (SourceLaw.asymmetry_adequate (QRec M seeds F) _).1 (by simpa using h)

theorem quotient_wellOrder : AllInternalWellOrders (QRec M seeds F) := by
  let t : Ground := .generator 0
  have h := transfer_ground M seeds F (SourceLaw.wellOrder : Formula Ground) (fun _ => t) (by
    intro ds
    change (SourceLaw.wellOrder : Formula U).eval M.E M.pair (fun _ => seedConfiguration M seeds ds 0)
    exact (SourceLaw.wellOrder_adequate M _).2 seeds.wellOrder)
  exact (SourceLaw.wellOrder_adequate (QRec M seeds F) _).1 (by simpa using h)

abbrev HC := TermHull (QOps M seeds F) (QGen M seeds F)
def HRec : Recovered (HC M seeds F) := pullbackRecovered (QRec M seeds F)
  (fun x => x.val) Subtype.ext (model_hull_surjective F (SeedOps M) (seedConfiguration M seeds))

theorem hull_law (φ : Formula (HC M seeds F)) (ρ : Val (HC M seeds F)) :
    φ.eval (HRec M seeds F).E (HRec M seeds F).pair ρ ↔
      (φ.map (fun x => x.val)).eval (QRec M seeds F).E (QRec M seeds F).pair (fun i => (ρ i).val) :=
  pullback_elementary _ _ Subtype.ext (model_hull_surjective F (SeedOps M) (seedConfiguration M seeds)) φ ρ

theorem hull_rank : ClosedRank (HRec M seeds F) (named (QOps M seeds F) (QGen M seeds F) 0) := by
  let r := named (QOps M seeds F) (QGen M seeds F) 0
  apply (SourceLaw.rank_adequate (HRec M seeds F) r (fun _ => r)).1
  apply (hull_law M seeds F _ _).2
  simpa [r,named] using (SourceLaw.rank_adequate (QRec M seeds F) _ (fun _ => QGen M seeds F 0)).2 (quotient_rank M seeds F)

theorem hull_inductive : InductiveIn (HRec M seeds F) (named (QOps M seeds F) (QGen M seeds F) 0) := by
  let r := named (QOps M seeds F) (QGen M seeds F) 0
  apply (SourceLaw.inductiveIn_adequate (HRec M seeds F) r (fun _ => r)).1
  apply (hull_law M seeds F _ _).2
  simpa [r,named] using (SourceLaw.inductiveIn_adequate (QRec M seeds F) _ (fun _ => QGen M seeds F 0)).2 (quotient_inductive M seeds F)

theorem hull_actualRank : LimitRankSyntax.Holds (HRec M seeds F)
    (named (QOps M seeds F) (QGen M seeds F) 0) := by
  let r := named (QOps M seeds F) (QGen M seeds F) 0
  unfold LimitRankSyntax.Holds
  apply (hull_law M seeds F _ _).2
  rw [Formula.map_comp]
  exact quotient_actualRank M seeds F

theorem hull_choice : HasChoiceSets (HRec M seeds F).E (fun _ => True) := by
  let r := named (QOps M seeds F) (QGen M seeds F) 0
  apply (SourceLaw.choice_adequate (HRec M seeds F) (fun _ => r)).1
  apply (hull_law M seeds F _ _).2
  simpa [r,named] using (SourceLaw.choice_adequate (QRec M seeds F) (fun _ => QGen M seeds F 0)).2 (quotient_choice M seeds F)

theorem hull_wellOrder : AllInternalWellOrders (HRec M seeds F) := by
  let r := named (QOps M seeds F) (QGen M seeds F) 0
  apply (SourceLaw.wellOrder_adequate (HRec M seeds F) (fun _ => r)).1
  apply (hull_law M seeds F _ _).2
  simpa [r,named] using (SourceLaw.wellOrder_adequate (QRec M seeds F) (fun _ => QGen M seeds F 0)).2 (quotient_wellOrder M seeds F)

theorem hull_asymmetry : ∀ x y, (HRec M seeds F).E x y → ¬ (HRec M seeds F).E y x :=
  fun x y => quotient_asymmetry M seeds F x.val y.val

include M seeds tails in
theorem all_demands_large : ∀ d : Demand SkolemSymbol,
    F.large (fun ds => d.holds (SeedOps M) M.E (seedConfiguration M seeds ds)) :=
  fun d => F.mono (fun ds hd => (seedConfiguration_spec M seeds ds).2 d hd) (tails d)

include M seeds tails

/-- Model-level assembly from a semantic source with a sequence of good ranks
    and an ultrafilter on finite requirements. This is NOT syntactic Con(ZFC). -/
theorem reconstructed_model_from_ranked_seed_model :
    ∃ (W : Type) (D : RankData W), LimitRankSyntax.Holds D.M D.rank ∧
      D.SatisfiesNFU ∧ D.SatisfiesETCS ∧
      ∃ I S, D.EndomorphismWitness I S ∧
        ∀ x y, D.In y → (D.M.E x y ↔ ∃ image,
          D.BEdge S (D.Bsingle y) image ∧ D.Bmem x image) := by
  let R := modelRel F (SeedOps M) M.E (seedConfiguration M seeds)
  have hind := model_indiscernibles F (SeedOps M) M.E (seedConfiguration M seeds) (all_demands_large M seeds F tails)
  have hinc := model_increasing F (SeedOps M) M.E (seedConfiguration M seeds) (all_demands_large M seeds F tails)
  have hmem (x y : HC M seeds F) : (HRec M seeds F).E x y ↔ R x.val y.val := Iff.rfl
  let D := movedRankOfIndiscernibles (QOps M seeds F) R (QGen M seeds F)
    hind (HRec M seeds F) hmem (hull_rank M seeds F) hinc
  have hi : D.SourceDedekindInfinity := by
    obtain ⟨a,ha,hzero,hs⟩ := hull_inductive M seeds F
    exact D.sourceInfinity_of_inductiveSet ⟨a,ha⟩ hzero hs (hull_asymmetry M seeds F)
  have hw : D.InternalWellOrders := fun a _ => hull_wellOrder M seeds F a
  exact ⟨HC M seeds F,D,hull_actualRank M seeds F,reconstructed_model_from_indiscernibles (QOps M seeds F) R (QGen M seeds F)
    hind (HRec M seeds F) hmem (hull_rank M seeds F) hinc (hull_choice M seeds F) hi hw⟩

/-- Retain the original model-level conclusion; the ranked version above is stronger. -/
theorem reconstructed_model_from_seed_model :
    ∃ (W : Type) (D : RankData W), D.SatisfiesNFU ∧ D.SatisfiesETCS ∧
      ∃ I S, D.EndomorphismWitness I S ∧
        ∀ x y, D.In y → (D.M.E x y ↔ ∃ image,
          D.BEdge S (D.Bsingle y) image ∧ D.Bmem x image) := by
  obtain ⟨W,D,_,h⟩ := reconstructed_model_from_ranked_seed_model M seeds F tails
  exact ⟨W,D,h⟩

end
end
end Holmes.ModelTheory
