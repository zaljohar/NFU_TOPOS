import Holmes.CartesianClosed
import Holmes.Classifier

namespace Holmes.RankData

universe u
variable {U : Type u} (D : RankData U)

abbrev Bempty : D.RankObj := ⟨D.M.empty,D.empty_in⟩

theorem Binitial (a : D.RankObj) : ∃ f : D.BHom D.Bempty a, ∀ g, g = f := by
  obtain ⟨f,hf⟩ := D.M.initial a.val
  let f' := D.toBHom (a := D.Bempty) (b := a) f
  have he : D.fromBHom f' = f := D.from_to_hom (a := D.Bempty) (b := a) f
  exact ⟨f',fun g => D.fromBHom_inj ((hf (D.fromBHom g)).trans he.symm)⟩

/-- ETCS properties on the reconstructed objects and ambient graph arrows.
    Terminal objects, binary products and equalizers are the finite-limit
    presentation. In the classifier property the terminal leg is unique. -/
structure SatisfiesETCS : Prop where
  initial : ∀ a, ∃ f : D.BHom D.Bempty a, ∀ g, g = f
  terminal : ∀ a, ∃ f : D.BHom a D.one, ∀ g, g = f
  products : ∀ a b, ∃ l : D.BHom (D.Bprod a b) a, ∃ r : D.BHom (D.Bprod a b) b,
    ∀ c (f : D.BHom c a) (g : D.BHom c b),
      ∃ h : D.BHom c (D.Bprod a b), D.Bcompose h l = f ∧ D.Bcompose h r = g ∧
        ∀ k : D.BHom c (D.Bprod a b), D.Bcompose k l = f →
          D.Bcompose k r = g → k = h
  equalizers : ∀ {a b} (f g : D.BHom a b),
    ∃ e : D.RankObj, ∃ i : D.BHom e a, D.Bcompose i f = D.Bcompose i g ∧
      ∀ c (h : D.BHom c a), D.Bcompose h f = D.Bcompose h g →
        ∃ k : D.BHom c e, D.Bcompose k i = h ∧
          ∀ l : D.BHom c e, D.Bcompose l i = h → l = k
  exponentials : ∀ a b, D.BIsExponential a b (D.Bexp a b)
  classifier : ∃ truth : D.BHom D.one D.truthValues,
    ∀ a b (m : D.BHom a b), D.BIsMono m →
      ∃ χ : D.BHom b D.truthValues, D.BTruthPullback m truth χ ∧
        ∀ ψ : D.BHom b D.truthValues, D.BTruthPullback m truth ψ → ψ = χ
  generator : ∀ {a b} (f g : D.BHom a b),
    (∀ p : D.BHom D.one a, D.Bcompose p f = D.Bcompose p g) → f = g
  nondegenerate : ¬ Nonempty (D.BHom D.one D.Bempty)
  naturalNumbers : ∃ n : D.RankObj, ∃ z : D.BHom D.one n, ∃ s : D.BHom n n, D.BNNO n z s
  choice : ∀ {a b} (f : D.BHom a b), D.BIsEpi f →
    ∃ s : D.BHom b a, D.Bcompose s f = D.Bidentity b

/-- The only extra inputs beyond RankData are a represented Dedekind-infinite
    object and internal well-ordering. Neither input assumes an ETCS property. -/
theorem etcs_of_infinity_and_wellOrdering
    {a : D.RankObj} {zero : U} (f : D.BHom a a)
    (hz : D.Bmem zero (D.j a.val)) (miss : ∀ x, ¬ D.BEdge f.code x zero)
    (injective : ∀ x y z, D.BEdge f.code x z → D.BEdge f.code y z → x = y)
    (wellOrdering : D.InternalWellOrders) : D.SatisfiesETCS where
  initial := D.Binitial
  terminal := D.Bterminal
  products := D.Bproduct
  equalizers := D.Bequalizer
  exponentials := D.Bexponential
  classifier := D.Bclassifier
  generator := D.BwellPointed
  nondegenerate := D.Bnondegenerate
  naturalNumbers := D.Bnno_of_dedekind f hz miss injective
  choice := D.Bchoice_of_wellOrdering wellOrdering

/-- Dedekind Infinity in the source rank, stated in source membership
    and with the successor coded as a source graph. -/
def SourceDedekindInfinity : Prop :=
  ∃ a : D.RankObj, ∃ zero : U, D.M.E zero a.val ∧
    ∃ f : D.M.Hom a.val a.val, D.M.Inj f ∧ ∀ x, ¬ D.M.Edge f.code x zero

/-- Construct the Dedekind witness from a source inductive set. The
    asymmetry premise is just the two-cycle prohibition used from Foundation. -/
theorem sourceInfinity_of_inductiveSet (a : D.RankObj)
    (emptyMem : D.M.E D.M.empty a.val)
    (succMem : ∀ x, D.M.E x a.val →
      ∃ y, D.M.E y a.val ∧ ∀ z, D.M.E z y ↔ D.M.E z x ∨ z = x)
    (asymmetric : ∀ x y, D.M.E x y → ¬ D.M.E y x) : D.SourceDedekindInfinity := by
  let φ : Formula U := .all 3 (.iff (.mem (v 3) (v 2))
    (.or (.mem (v 3) (v 1)) (.eq (v 3) (v 1))))
  obtain ⟨r,hr⟩ := D.M.graph a.val a.val φ
    (fun x y => ∀ z, D.M.E z y ↔ D.M.E z x ∨ z = x) (by
      intro ρ
      simp [φ,Formula.eval,Term.eval,put])
  let f : D.M.Hom a.val a.val := ⟨r,D.M.map_of_spec hr succMem (by
    intro x y z _ _ _ hy hz
    exact D.M.ext (fun w => (hy w).trans (hz w).symm))⟩
  refine ⟨a,D.M.empty,emptyMem,f,?_,?_⟩
  · intro x y z hx hy
    have sx := ((D.M.edge_spec hr x z).1 hx).2.2
    have sy := ((D.M.edge_spec hr y z).1 hy).2.2
    have hxy := (sy x).1 ((sx x).2 (Or.inr rfl))
    have hyx := (sx y).1 ((sy y).2 (Or.inr rfl))
    rcases hxy with he | he
    · rcases hyx with hf | hf
      · exact (asymmetric x y he hf).elim
      · exact hf.symm
    · exact he
  · intro x hx
    have spec := ((D.M.edge_spec hr x D.M.empty).1 hx).2.2
    exact D.M.mem_empty x ((spec x).2 (Or.inr rfl))

theorem etcs_of_source_infinity_and_wellOrdering
    (infinity : D.SourceDedekindInfinity) (wellOrdering : D.InternalWellOrders) :
    D.SatisfiesETCS := by
  obtain ⟨a,zero,hz,f,hinj,hmiss⟩ := infinity
  let f' := D.toBHom (a := a) (b := a) f
  refine D.etcs_of_infinity_and_wellOrdering f' ((D.recover a.property zero).2 hz)
    (fun x hx => hmiss x ((D.toBHom_edge f x zero).1 hx)) ?_ wellOrdering
  intro x y z hx hy
  exact hinj x y z ((D.toBHom_edge f x z).1 hx) ((D.toBHom_edge f y z).1 hy)

end Holmes.RankData
