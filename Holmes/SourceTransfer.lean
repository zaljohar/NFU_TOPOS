import Holmes.DiagramModel
import Holmes.MovedRank

/-! Transfer the represented source operations to the Skolem-term model.
    Each transfer uses an explicit finite formula. In particular Separation
    is transferred one syntactic instance at a time, with arbitrary parameters.
    This is not comprehension for arbitrary Lean predicates. -/
namespace Holmes.ModelTheory
noncomputable section
universe u v

section
variable {U : Type u} {I : Type v}
variable (M : Recovered U) (F : TruthFilter I)
variable (ops : ∀ {n}, SkolemSymbol n → (Fin n → U) → U)
variable (config : I → Int → U)
variable (laws : SkolemLaws M.E M.pair ops)

abbrev Q := TermModel F ops config
abbrev Rel := modelRel F ops M.E config
abbrev KP := modelPair F ops config
abbrev Coord (i : I) (x : Q F ops config) : U := coord ops config i (rep F ops config x)

include laws

theorem transfer_formula (φ : Formula (Q F ops config))
    (ρ : Val (Q F ops config))
    (h : ∀ i, (φ.map (Coord F ops config i)).eval M.E M.pair
      (fun j => Coord F ops config i (ρ j))) :
    φ.eval (Rel M F ops config) (KP F ops config) ρ :=
  (los_parameters F ops M.E M.pair config laws φ ρ).2 (F.mono (fun i _ => h i) F.top)

theorem transfer_ext (a b : Q F ops config)
    (h : ∀ x, Rel M F ops config x a ↔ Rel M F ops config x b) : a = b := by
  let φ : Formula (Q F ops config) := .imp (.all 0 (.iff (.mem (v 0) (k a)) (.mem (v 0) (k b)))) (.eq (k a) (k b))
  have H := transfer_formula M F ops config laws φ (fun _ => a) (by
    intro i
    simp [φ,Formula.map,Term.map,Formula.eval,Term.eval,put]
    exact fun e => M.ext e)
  exact (show (∀ x, Rel M F ops config x a ↔ Rel M F ops config x b) → a = b from by
    simpa [φ,Formula.eval,Term.eval,put] using H) h

theorem transfer_empty : ∃ a : Q F ops config, ∀ x, ¬ Rel M F ops config x a := by
  let φ : Formula (Q F ops config) := .ex 1 (.all 0 (.not (.mem (v 0) (v 1))))
  have H := transfer_formula M F ops config laws φ (fun _ => modelName F ops config 0) (by
    intro i
    simp [φ,Formula.map,Term.map,Formula.eval,Term.eval,put]
    exact ⟨M.empty,M.mem_empty⟩)
  simpa [φ,Formula.eval,Term.eval,put] using H

theorem transfer_upair (a b : Q F ops config) : ∃ p, ∀ x,
    Rel M F ops config x p ↔ x = a ∨ x = b := by
  let φ : Formula (Q F ops config) := .ex 1 (.all 0 (.iff (.mem (v 0) (v 1))
    (.or (.eq (v 0) (k a)) (.eq (v 0) (k b)))))
  have H := transfer_formula M F ops config laws φ (fun _ => a) (by
    intro i
    simp [φ,Formula.map,Term.map,Formula.eval,Term.eval,put]
    exact ⟨M.upair (Coord F ops config i a) (Coord F ops config i b),fun x => M.mem_upair x _ _⟩)
  simpa [φ,Formula.eval,Term.eval,put] using H

theorem transfer_union (a : Q F ops config) : ∃ p, ∀ x,
    Rel M F ops config x p ↔ ∃ b, Rel M F ops config b a ∧ Rel M F ops config x b := by
  let φ : Formula (Q F ops config) := .ex 1 (.all 0 (.iff (.mem (v 0) (v 1))
    (.ex 2 (.and (.mem (v 2) (k a)) (.mem (v 0) (v 2))))))
  have H := transfer_formula M F ops config laws φ (fun _ => a) (by
    intro i
    simp [φ,Formula.map,Term.map,Formula.eval,Term.eval,put]
    exact ⟨M.union (Coord F ops config i a),fun x => M.mem_union x _⟩)
  simpa [φ,Formula.eval,Term.eval,put] using H

theorem transfer_power (a : Q F ops config) : ∃ p, ∀ x,
    Rel M F ops config x p ↔ ∀ y, Rel M F ops config y x → Rel M F ops config y a := by
  let φ : Formula (Q F ops config) := .ex 1 (.all 0 (.iff (.mem (v 0) (v 1))
    (.all 2 (.imp (.mem (v 2) (v 0)) (.mem (v 2) (k a))))))
  have H := transfer_formula M F ops config laws φ (fun _ => a) (by
    intro i
    simp [φ,Formula.map,Term.map,Formula.eval,Term.eval,put]
    exact ⟨M.power (Coord F ops config i a),fun x => M.mem_power x _⟩)
  simpa [φ,Formula.eval,Term.eval,put] using H

noncomputable def qEmpty : Q F ops config := Classical.choose (transfer_empty M F ops config laws)
noncomputable def qUpair (a b : Q F ops config) : Q F ops config := Classical.choose (transfer_upair M F ops config laws a b)
noncomputable def qUnion (a : Q F ops config) : Q F ops config := Classical.choose (transfer_union M F ops config laws a)
noncomputable def qPower (a : Q F ops config) : Q F ops config := Classical.choose (transfer_power M F ops config laws a)

theorem transfer_kuratowski (a b : Q F ops config) :
    KP F ops config a b = qUpair M F ops config laws (qUpair M F ops config laws a a) (qUpair M F ops config laws a b) := by
  let φ : Formula (Q F ops config) := .ex 1 (.ex 2 (.and
    (.all 0 (.iff (.mem (v 0) (v 1)) (.eq (v 0) (k a))))
    (.and (.all 0 (.iff (.mem (v 0) (v 2)) (.or (.eq (v 0) (k a)) (.eq (v 0) (k b)))))
      (.all 0 (.iff (.mem (v 0) (.pair (k a) (k b))) (.or (.eq (v 0) (v 1)) (.eq (v 0) (v 2))))))))
  have H := transfer_formula M F ops config laws φ (fun _ => a) (by
    intro i
    simp [φ,Formula.map,Term.map,Formula.eval,Term.eval,put]
    let x := Coord F ops config i a
    let y := Coord F ops config i b
    exact ⟨M.single x,fun z => M.mem_single z x,M.upair x y,fun z => M.mem_upair z x y,
      fun z => M.mem_upair z (M.single x) (M.upair x y)⟩)
  have HH : ∃ p r, (∀ x, Rel M F ops config x p ↔ x = a) ∧
      (∀ x, Rel M F ops config x r ↔ x = a ∨ x = b) ∧
      (∀ x, Rel M F ops config x (KP F ops config a b) ↔ x = p ∨ x = r) := by
    simpa [φ,Formula.eval,Term.eval,put] using H
  obtain ⟨p,r,hp,hr,hpr⟩ := HH
  have ep : p = qUpair M F ops config laws a a := transfer_ext M F ops config laws _ _ (by
    intro x
    rw [hp x]
    exact ((Classical.choose_spec (transfer_upair M F ops config laws a a) x).trans (by simp)).symm)
  have er : r = qUpair M F ops config laws a b := transfer_ext M F ops config laws _ _ (fun x =>
    (hr x).trans (Classical.choose_spec (transfer_upair M F ops config laws a b) x).symm)
  apply transfer_ext M F ops config laws
  intro x
  rw [hpr x,ep,er]
  exact (Classical.choose_spec (transfer_upair M F ops config laws _ _) x).symm

/-- The separation formula uses a fresh *free* witness variable 1. The
    frozen body has only variable 0 free, so no capture is possible, even
    if the original body has nested binders with name 1. -/
def separationFormula {A : Type u} (a : A) (φ : Formula A) (ρ : Val A) : Formula A :=
  .ex 1 (.all 0 (.iff (.mem (v 0) (v 1)) (.and (.mem (v 0) (k a)) (φ.freeze ρ [0]))))

omit laws in
theorem separationFormula_eval {A : Type u} {B : Type v} (a : A) (φ : Formula A) (ρ : Val A)
    (f : A → B) (E : B → B → Prop) (p : B → B → B) (σ : Val B) :
    ((separationFormula a φ ρ).map f).eval E p σ ↔
    ∃ b, ∀ x, E x b ↔ E x (f a) ∧ (φ.map f).eval E p (put (fun j => f (ρ j)) 0 x) := by
  unfold separationFormula
  simp only [Formula.map,Formula.eval,Term.map,Term.eval]
  apply exists_congr
  intro b
  apply forall_congr'
  intro x
  rw [φ.freeze_eval f ρ [0] E p _,mergeVal_single]
  simp [put]

theorem transfer_separation (a : Q F ops config) (φ : Formula (Q F ops config))
    (ρ : Val (Q F ops config)) : ∃ b, ∀ x,
    Rel M F ops config x b ↔ Rel M F ops config x a ∧
      φ.eval (Rel M F ops config) (KP F ops config) (put ρ 0 x) := by
  have h := transfer_formula M F ops config laws (separationFormula a φ ρ) ρ (by
    intro i
    apply (separationFormula_eval a φ ρ (Coord F ops config i) M.E M.pair _).2
    exact M.separation (Coord F ops config i a) (φ.map (Coord F ops config i)) (fun j => Coord F ops config i (ρ j)))
  have he := (separationFormula_eval a φ ρ id (Rel M F ops config) (KP F ops config) ρ)
  simpa only [Formula.map_id,id] using he.mp (by simpa only [Formula.map_id] using h)

/-- Actual Recovered structure on the term quotient. No model axiom is
    added here; all fields are derived via the truth lemma. -/
noncomputable def recoveredTermModel : Recovered (Q F ops config) where
  E := Rel M F ops config
  empty := qEmpty M F ops config laws
  upair := qUpair M F ops config laws
  union := qUnion M F ops config laws
  power := qPower M F ops config laws
  ext := fun {a b} h => transfer_ext M F ops config laws a b h
  mem_empty := Classical.choose_spec (transfer_empty M F ops config laws)
  mem_upair := fun x a b => Classical.choose_spec (transfer_upair M F ops config laws a b) x
  mem_union := fun x a => Classical.choose_spec (transfer_union M F ops config laws a) x
  mem_power := fun x a => Classical.choose_spec (transfer_power M F ops config laws a) x
  separation := by
    intro a φ ρ
    have he : KP F ops config = fun y z => qUpair M F ops config laws (qUpair M F ops config laws y y) (qUpair M F ops config laws y z) :=
      funext fun x => funext fun y => transfer_kuratowski M F ops config laws x y
    simpa only [← he] using transfer_separation M F ops config laws a φ ρ

end
end
end Holmes.ModelTheory
