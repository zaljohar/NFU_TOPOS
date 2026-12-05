import Holmes.WeakSource
import Mathlib.Order.Filter.Ultrafilter.Defs

/-! Small adapter using the documented Mathlib ultrafilter lemma. The filter
is metatheoretic: no ultrafilter or choice function is asserted to belong to
the source set-theoretic model. The original adapter remains for history. -/
namespace Holmes.ModelTheory.FinalFilter
noncomputable section
universe u

def finiteDemands (A : Type u) : Filter (List A) where
  sets := {p | ∃ req : List A, ∀ ds, (∀ d, d ∈ req → d ∈ ds) → ds ∈ p}
  univ_sets := ⟨[],fun _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    intro p q hp hpq
    obtain ⟨req,h⟩ := hp
    exact ⟨req,fun ds hd => hpq (h ds hd)⟩
  inter_sets := by
    intro p q hp hq
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    refine ⟨a++b,fun ds hd => ?_⟩
    exact ⟨ha ds (fun d h => hd d (List.mem_append.mpr (Or.inl h))),
      hb ds (fun d h => hd d (List.mem_append.mpr (Or.inr h)))⟩

theorem finiteDemands_neBot (A : Type u) : (finiteDemands A).NeBot := by
  refine ⟨?_⟩
  intro h
  have he : (∅ : Set (List A)) ∈ finiteDemands A := (Filter.empty_mem_iff_bot).2 h
  obtain ⟨req,hr⟩ := he
  exact hr req (fun _ hd => hd)

def ultra (A : Type u) : Ultrafilter (List A) := by
  letI : (finiteDemands A).NeBot := finiteDemands_neBot A
  exact Ultrafilter.of (finiteDemands A)

theorem ultra_le (A : Type u) : (ultra A : Filter (List A)) ≤ finiteDemands A := by
  letI : (finiteDemands A).NeBot := finiteDemands_neBot A
  exact Ultrafilter.of_le (finiteDemands A)

def truthFilter (A : Type u) : TruthFilter (List A) where
  large p := {ds | p ds} ∈ (ultra A : Filter (List A))
  top := Filter.univ_mem
  proper := by
    intro h
    exact Ultrafilter.empty_notMem (f := ultra A) (show (∅ : Set (List A)) ∈ ultra A from h)
  mono := fun h hp => Filter.mem_of_superset hp (fun ds hd => h ds hd)
  inter := fun hp hq => Filter.inter_mem hp hq
  decisive p := Ultrafilter.em (ultra A) p

theorem tail_large (A : Type u) (a : A) : (truthFilter A).large (fun ds => a ∈ ds) := by
  apply ultra_le A
  exact ⟨[a],fun ds h => h a (by simp)⟩

end
end Holmes.ModelTheory.FinalFilter
