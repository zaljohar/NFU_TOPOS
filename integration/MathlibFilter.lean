import Holmes.WeakSource
import Mathlib.Order.Filter.Ultrafilter.Defs

/-! Optional adapter: needs a Mathlib revision compatible with the project's
    pinned toolchain. No new axiom is declared. The dependency and this file
    have not been compiled in the present environment. -/
namespace Holmes.ModelTheory
noncomputable section
universe u

def finiteDemandFilter (A : Type u) : Filter (List A) where
  sets := {p | ∃ req : List A, ∀ ds, (∀ d, d ∈ req → d ∈ ds) → ds ∈ p}
  univ_sets := ⟨[],fun _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro p q ⟨req,h⟩ hpq
    exact ⟨req,fun ds hd => hpq (h ds hd)⟩
  inter_sets := by
    rintro p q ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a++b,fun ds hd => ?_⟩
    exact ⟨ha ds (fun d h => hd d (List.mem_append.mpr (Or.inl h))),
      hb ds (fun d h => hd d (List.mem_append.mpr (Or.inr h)))⟩

theorem finiteDemandFilter_neBot (A : Type u) : (finiteDemandFilter A).NeBot := by
  refine ⟨?_⟩
  intro h
  have he : (∅ : Set (List A)) ∈ finiteDemandFilter A := by rw [h]; simp
  obtain ⟨req,hr⟩ := he
  exact hr req (fun _ hd => hd)

def demandUltrafilter (A : Type u) : Ultrafilter (List A) := by
  letI : (finiteDemandFilter A).NeBot := finiteDemandFilter_neBot A
  exact Ultrafilter.of (finiteDemandFilter A)

theorem demandUltrafilter_le (A : Type u) :
    (demandUltrafilter A : Filter (List A)) ≤ finiteDemandFilter A := by
  letI : (finiteDemandFilter A).NeBot := finiteDemandFilter_neBot A
  exact Ultrafilter.of_le (finiteDemandFilter A)

def demandTruthFilter (A : Type u) : TruthFilter (List A) where
  large p := ∀ᶠ ds in (demandUltrafilter A : Filter (List A)), p ds
  top := Filter.univ_mem
  proper := by
    intro h
    exact (demandUltrafilter A).empty_notMem (show (∅ : Set (List A)) ∈ demandUltrafilter A from h)
  mono := fun h hp => Filter.mem_of_superset hp (fun ds hd => h ds hd)
  inter := fun hp hq => Filter.inter_mem hp hq
  decisive := (demandUltrafilter A).em

theorem demandTail_large (A : Type u) (a : A) : (demandTruthFilter A).large (fun ds => a ∈ ds) := by
  apply demandUltrafilter_le A
  exact ⟨[a],fun ds h => h a (by simp)⟩

/-- All combinatorial/compactness inputs are now derived from the semantic
    seed model. This is not yet the syntactic ZFC-relative theorem. -/
theorem reconstructed_model_from_semantic_seeds {U : Type u}
    (M : Recovered U) (seeds : SourceSeeds M) :
    ∃ (W : Type) (D : RankData W), D.SatisfiesNFU ∧ D.SatisfiesETCS ∧
      ∃ I S, D.EndomorphismWitness I S ∧
        ∀ x y, D.In y → (D.M.E x y ↔ ∃ image,
          D.BEdge S (D.Bsingle y) image ∧ D.Bmem x image) :=
  reconstructed_model_from_seed_model M seeds (demandTruthFilter (Demand SkolemSymbol))
    (demandTail_large (Demand SkolemSymbol))

/-- No explicit filter or infinite seed sequence is an input. Still a
    semantic source-model theorem, not syntactic relative consistency. -/
theorem reconstructed_model_from_Zermelo_LR_model {U : Type u}
    (M : Recovered U) (foundation : InternalFoundation M)
    (LR : ∀ n, (LRsentence n : Formula U).eval M.E M.pair (fun _ => M.empty))
    (wellOrder : AllInternalWellOrders M) :
    ∃ (W : Type) (D : RankData W), LimitRankSyntax.Holds D.M D.rank ∧
      D.SatisfiesNFU ∧ D.SatisfiesETCS ∧
      ∃ I S, D.EndomorphismWitness I S ∧
        ∀ x y, D.In y → (D.M.E x y ↔ ∃ image,
          D.BEdge S (D.Bsingle y) image ∧ D.Bmem x image) :=
  reconstructed_model_from_Zermelo_LR M foundation LR wellOrder
    (demandTruthFilter (Demand SkolemSymbol)) (demandTail_large (Demand SkolemSymbol))

end
end Holmes.ModelTheory
