import Holmes.Stratified
import Holmes.ETCS

namespace Holmes

universe u

/-- A choice set meets each set of a disjoint family in one element and
    contains only elements of the family union. -/
def HasChoiceSets {U : Type u} (member : U → U → Prop) (isSet : U → Prop) : Prop :=
  ∀ family, isSet family →
    (∀ a, member a family → isSet a ∧ ∃ x, member x a) →
    (∀ a b x, member a family → member b family → member x a → member x b → a = b) →
    ∃ selected, isSet selected ∧
      (∀ x, member x selected → ∃ a, member a family ∧ member x a) ∧
      ∀ a, member a family → ∃ x, member x a ∧ member x selected ∧
        ∀ y, member y a → member y selected → y = x

namespace RankData

variable {U : Type u} (D : RankData U)

theorem nfu_choice_sets (choice : HasChoiceSets D.M.E (fun _ => True)) :
    HasChoiceSets D.Bmem D.BSet := by
  intro family hf hnonempty hdisjoint
  let ordinaryFamily := D.inv family
  have familyRep (a : U) : D.Bmem a family ↔ D.M.E a ordinaryFamily := by
    have he := D.rep_mem (D.bset_preimage hf) a
    simpa only [D.right] using he
  obtain ⟨selected,_,hsub,hchoose⟩ := choice ordinaryFamily trivial (by
    intro a ha
    obtain ⟨_,x,hx⟩ := hnonempty a ((familyRep a).2 ha)
    exact ⟨trivial,D.j x,hx.1⟩) (by
    intro a b z ha hb hza hzb
    have ha' := (familyRep a).2 ha
    have hb' := (familyRep b).2 hb
    exact hdisjoint a b (D.inv z) ha' hb'
      ⟨by simpa only [D.right] using hza,(hnonempty a ha').1⟩
      ⟨by simpa only [D.right] using hzb,(hnonempty b hb').1⟩)
  have hs : D.BSet selected := by
    intro z hz
    obtain ⟨a,ha,hza⟩ := hsub z hz
    exact (hnonempty a ((familyRep a).2 ha)).1 z hza
  refine ⟨selected,hs,?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,hxa⟩ := hsub (D.j x) hx.1
    have ha' := (familyRep a).2 ha
    exact ⟨a,ha',hxa,(hnonempty a ha').1⟩
  · intro a ha
    obtain ⟨z,hza,hzs,hunique⟩ := hchoose a ((familyRep a).1 ha)
    refine ⟨D.inv z,⟨?_,(hnonempty a ha).1⟩,⟨?_,hs⟩,?_⟩
    · simpa only [D.right] using hza
    · simpa only [D.right] using hzs
    · intro y hy hys
      have eq := hunique (D.j y) hy.1 hys.1
      simpa only [D.left] using congrArg D.inv eq

def NFUDedekindInfinity : Prop :=
  ∃ a zero f, D.BSet a ∧ D.Bmem zero a ∧ D.BMapOn a a f ∧
    (∀ x y z, D.BEdge f x z → D.BEdge f y z → x = y) ∧
    ∀ x, ¬ D.BEdge f x zero

theorem nfu_infinity_of_source (infinity : D.SourceDedekindInfinity) :
    D.NFUDedekindInfinity := by
  obtain ⟨a,zero,hz,f,hinj,hmiss⟩ := infinity
  let g := D.toBHom (a := a) (b := a) f
  exact ⟨D.j a.val,zero,g.code,
    D.rep_set (fun x hx => D.transitive x a.val hx a.property),
    (D.recover a.property zero).2 hz,g.valid,
    fun x y z hx hy => hinj x y z ((D.toBHom_edge f x z).1 hx) ((D.toBHom_edge f y z).1 hy),
    fun x hx => hmiss x ((D.toBHom_edge f x zero).1 hx)⟩

/-- Schematic NFU satisfaction in the ordinary equality, membership and
    sethood language. Infinity is Dedekind Infinity and Choice is formulated
    by transversals of disjoint nonempty families. -/
structure SatisfiesNFU : Prop where
  membership_sethood : ∀ x a, D.Bmem x a → D.BSet a
  weak_extensionality : ∀ a b, D.BSet a → D.BSet b →
    (∀ x, D.In x → (D.Bmem x a ↔ D.Bmem x b)) → a = b
  comprehension : ∀ (φ : NFUFormula), φ.HasStratification → ∀ ρ : Val U,
    ∃ a, D.In a ∧ D.BSet a ∧
      ∀ x, D.Bmem x a ↔ D.In x ∧ D.nfuEval (put ρ 0 x) φ
  infinity : D.NFUDedekindInfinity
  choice : HasChoiceSets D.Bmem D.BSet

theorem nfu_from_source (infinity : D.SourceDedekindInfinity)
    (choice : HasChoiceSets D.M.E (fun _ => True)) : D.SatisfiesNFU where
  membership_sethood := fun _ _ => D.nfu_membership_implies_sethood
  weak_extensionality := fun _ _ => D.nfu_weak_extensionality
  comprehension := D.nfu_comprehension
  infinity := D.nfu_infinity_of_source infinity
  choice := D.nfu_choice_sets choice

theorem reconstructed_model_from_source (infinity : D.SourceDedekindInfinity)
    (choice : HasChoiceSets D.M.E (fun _ => True))
    (wellOrdering : D.InternalWellOrders) :
    D.SatisfiesNFU ∧ D.SatisfiesETCS ∧
    ∃ I S, D.EndomorphismWitness I S ∧
      ∀ x y, D.In y → (D.M.E x y ↔
        ∃ image, D.BEdge S (D.Bsingle y) image ∧ D.Bmem x image) :=
  ⟨D.nfu_from_source infinity choice,D.etcs_of_source_infinity_and_wellOrdering
    infinity wellOrdering,D.reconstruction_via_endomorphism⟩

end RankData
end Holmes
