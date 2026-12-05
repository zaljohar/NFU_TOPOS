import Holmes.SkolemBridge
import Holmes.FiniteDiagrams

/-! Compactness specialized to a Skolem term model.  Only ground terms are
    quotiented.  Existential witnesses are represented by actual finite-arity
    Skolem terms, not by new arbitrary functions on the quotient. The
    ultrafilter-extension input is isolated as `TruthFilter` below. -/
namespace Holmes.ModelTheory
noncomputable section
universe u v

structure TruthFilter (I : Type u) where
  large : (I → Prop) → Prop
  top : large (fun _ => True)
  proper : ¬ large (fun _ => False)
  mono : ∀ {p q}, (∀ i, p i → q i) → large p → large q
  inter : ∀ {p q}, large p → large q → large (fun i => p i ∧ q i)
  decisive : ∀ p, large p ∨ large (fun i => ¬ p i)

namespace TruthFilter
variable {I : Type u} (F : TruthFilter I)

theorem congr {p q : I → Prop} (h : ∀ i, p i ↔ q i) : F.large p ↔ F.large q :=
  ⟨F.mono (fun i => (h i).1),F.mono (fun i => (h i).2)⟩

theorem large_and (p q : I → Prop) : F.large (fun i => p i ∧ q i) ↔ F.large p ∧ F.large q :=
  ⟨fun h => ⟨F.mono (fun _ => And.left) h,F.mono (fun _ => And.right) h⟩,fun h => F.inter h.1 h.2⟩

theorem large_not (p : I → Prop) : F.large (fun i => ¬ p i) ↔ ¬ F.large p := by
  constructor
  · intro hn hp
    exact F.proper (F.mono (fun _ h => h.2 h.1) (F.inter hp hn))
  · intro hn
    exact (F.decisive p).resolve_left hn

theorem large_or (p q : I → Prop) : F.large (fun i => p i ∨ q i) ↔ F.large p ∨ F.large q := by
  classical
  constructor
  · intro h
    by_cases hp : F.large p
    · exact Or.inl hp
    · exact Or.inr (F.mono (fun _ h => h.1.resolve_left h.2) (F.inter h ((F.large_not p).2 hp)))
  · intro h
    exact h.elim (F.mono (fun _ => Or.inl)) (F.mono (fun _ => Or.inr))

theorem large_imp (p q : I → Prop) : F.large (fun i => p i → q i) ↔ (F.large p → F.large q) := by
  classical
  constructor
  · intro h hp
    exact F.mono (fun _ h => h.1 h.2) (F.inter h hp)
  · intro h
    by_cases hp : F.large p
    · exact F.mono (fun _ hq _ => hq) (h hp)
    · exact F.mono (fun _ hn he => (hn he).elim) ((F.large_not p).2 hp)

theorem large_iff (p q : I → Prop) : F.large (fun i => p i ↔ q i) ↔ (F.large p ↔ F.large q) := by
  classical
  constructor
  · intro h
    exact ⟨fun hp => F.mono (fun _ z => z.1.1 z.2) (F.inter h hp),
      fun hq => F.mono (fun _ z => z.1.2 z.2) (F.inter h hq)⟩
  · intro h
    by_cases hp : F.large p
    · exact F.mono (fun _ z => ⟨fun _ => z.2,fun _ => z.1⟩) (F.inter hp (h.1 hp))
    · have hq : ¬ F.large q := fun hq => hp (h.2 hq)
      exact F.mono (fun _ z => ⟨fun a => (z.1 a).elim,fun b => (z.2 b).elim⟩)
        (F.inter ((F.large_not p).2 hp) ((F.large_not q).2 hq))

theorem finite_all {n : Nat} (p : Fin n → I → Prop) (h : ∀ j, F.large (p j)) :
    F.large (fun i => ∀ j, p j i) := by
  induction n with
  | zero => exact F.mono (fun _ _ j => Fin.elim0 j) F.top
  | succ n ih =>
    exact F.mono (fun _ z j => Fin.cases z.1 (fun k => z.2 k) j)
      (F.inter (h 0) (ih (fun j => p j.succ) (fun j => h j.succ)))
end TruthFilter

section TermModel
variable {U : Type u} {I : Type v}
variable (F : TruthFilter I) (ops : ∀ {n}, SkolemSymbol n → (Fin n → U) → U)
variable (R : U → U → Prop) (q : U → U → U) (config : I → Int → U)

abbrev Ground := HullTerm SkolemSymbol Int

def coord (i : I) (t : Ground) : U := t.eval ops (config i)

def termSetoid : Setoid Ground where
  r t s := F.large (fun i => coord ops config i t = coord ops config i s)
  iseqv := ⟨fun _ => F.mono (fun _ _ => rfl) F.top,
    fun h => F.mono (fun _ e => e.symm) h,
    fun h k => F.mono (fun _ e => e.1.trans e.2) (F.inter h k)⟩

abbrev TermModel := Quotient (termSetoid F ops config)

def cls (t : Ground) : TermModel F ops config := Quotient.mk _ t

theorem class_eq (t s : Ground) : cls F ops config t = cls F ops config s ↔
    F.large (fun i => coord ops config i t = coord ops config i s) :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound (s := termSetoid F ops config) h⟩

theorem exists_term_rep (x : TermModel F ops config) : ∃ t, cls F ops config t = x := by
  refine Quotient.ind (motive := fun x => ∃ t, cls F ops config t = x) (fun t => ?_) x
  exact ⟨t,rfl⟩

noncomputable def rep (x : TermModel F ops config) : Ground := Classical.choose (exists_term_rep F ops config x)
theorem rep_eq (x : TermModel F ops config) : cls F ops config (rep F ops config x) = x :=
  Classical.choose_spec (exists_term_rep F ops config x)

noncomputable def modelRel (x y : TermModel F ops config) : Prop :=
  F.large (fun i => R (coord ops config i (rep F ops config x)) (coord ops config i (rep F ops config y)))

theorem modelRel_cls (t s : Ground) : modelRel F ops R config (cls F ops config t) (cls F ops config s) ↔
    F.large (fun i => R (coord ops config i t) (coord ops config i s)) := by
  have ht := (class_eq F ops config _ _).1 (rep_eq F ops config (cls F ops config t))
  have hs := (class_eq F ops config _ _).1 (rep_eq F ops config (cls F ops config s))
  constructor <;> intro h
  · exact F.mono (fun i e => by simpa only [e.2.1,e.2.2] using e.1) (F.inter h (F.inter ht hs))
  · exact F.mono (fun i e => by simpa only [e.2.1,e.2.2] using e.1) (F.inter h (F.inter ht hs))

noncomputable def modelOp {n : Nat} (s : SkolemSymbol n)
    (args : Fin n → TermModel F ops config) : TermModel F ops config :=
  cls F ops config (.apply s (fun j => rep F ops config (args j)))

theorem modelOp_cls {n : Nat} (s : SkolemSymbol n) (args : Fin n → Ground) :
    modelOp F ops config s (fun j => cls F ops config (args j)) = cls F ops config (.apply s args) := by
  apply (class_eq F ops config _ _).2
  have he (j : Fin n) := (class_eq F ops config _ _).1 (rep_eq F ops config (cls F ops config (args j)))
  apply F.mono _ (F.finite_all _ he)
  intro i hi
  change ops s (fun j => coord ops config i (rep F ops config (cls F ops config (args j)))) =
    ops s (fun j => coord ops config i (args j))
  exact congrArg (ops s) (funext hi)

noncomputable def modelPair (x y : TermModel F ops config) : TermModel F ops config :=
  modelOp F ops config .pair (Fin.cases x (fun _ => y))

def groundOf (ρ : Val Ground) : Term Ground → Ground
  | .var n => ρ n
  | .par t => t
  | .pair t s => .apply .pair (Fin.cases (groundOf ρ t) (fun _ => groundOf ρ s))

theorem ground_eval_cls (ρ : Val Ground) (t : Term Ground) :
    (t.map (cls F ops config)).eval (modelPair F ops config) (fun i => cls F ops config (ρ i)) =
      cls F ops config (groundOf ρ t) := by
  induction t with
  | var | par => rfl
  | pair t s ht hs =>
    simp only [Term.map,Term.eval,ht,hs,groundOf,modelPair]
    rw [← modelOp_cls F ops config .pair (Fin.cases (groundOf ρ t) (fun _ => groundOf ρ s))]
    congr 1
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

theorem ground_eval_at (laws : SkolemLaws R q ops) (i : I) (ρ : Val Ground) (t : Term Ground) :
    (t.map (coord ops config i)).eval q (fun j => coord ops config i (ρ j)) = coord ops config i (groundOf ρ t) := by
  induction t with
  | var | par => rfl
  | pair t s ht hs =>
    simp only [Term.map,Term.eval,ht,hs,groundOf]
    let args : Fin 2 → Ground := Fin.cases (groundOf ρ t) (fun _ => groundOf ρ s)
    change _ = ops .pair (fun j => coord ops config i (args j))
    rw [← laws.1]
    apply congrArg (ops .pair)
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> rfl

def modelEval (φ : Formula Ground) (ρ : Val Ground) : Prop :=
  (φ.map (cls F ops config)).eval (modelRel F ops R config) (modelPair F ops config)
    (fun j => cls F ops config (ρ j))

def coordinateEval (φ : Formula Ground) (ρ : Val Ground) (i : I) : Prop :=
  (φ.map (coord ops config i)).eval R q (fun j => coord ops config i (ρ j))

/-- Existential step of Łoś. The single witness term works simultaneously
    in all coordinates where the existential statement is true. -/
theorem los_exists (laws : SkolemLaws R q ops) (φ : Formula Ground) (n : Nat) (ρ : Val Ground)
    (ih : ∀ σ, modelEval F ops R config φ σ ↔ F.large (coordinateEval ops R q config φ σ)) :
    modelEval F ops R config (.ex n φ) ρ ↔ F.large (coordinateEval ops R q config (.ex n φ) ρ) := by
  change (∃ x, (φ.map (cls F ops config)).eval (modelRel F ops R config) (modelPair F ops config)
      (put (fun j => cls F ops config (ρ j)) n x)) ↔
    F.large (fun i => ∃ y, (φ.map (coord ops config i)).eval R q
      (put (fun j => coord ops config i (ρ j)) n y))
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨t,rfl⟩ := exists_term_rep F ops config x
    rw [← map_put] at hx
    have h := (ih (put ρ n t)).1 hx
    apply F.mono _ h
    intro i hi
    refine ⟨coord ops config i t,?_⟩
    simpa only [coordinateEval,map_put] using hi
  · intro h
    obtain ⟨k,ψ,args,adequate⟩ := formula_freeze_except (B := U) φ n ρ
    let t : Ground := .apply (.witness ψ) args
    have H : F.large (coordinateEval ops R q config φ (put ρ n t)) := by
      apply F.mono _ h
      intro i hi
      obtain ⟨y,hy⟩ := hi
      have hex : ∃ z, (ψ.map (fun j => coord ops config i (args j))).eval R q (fun _ => z) :=
        ⟨y,(adequate (coord ops config i) R q y).2 hy⟩
      have hw := laws.2 k ψ (fun j => coord ops config i (args j)) hex
      have ht := (adequate (coord ops config i) R q (coord ops config i t)).1 hw
      simpa only [coordinateEval,map_put] using ht
    refine ⟨cls F ops config t,?_⟩
    rw [← map_put]
    exact (ih _).2 H

/-- The truth lemma for the entire original first-order language. -/
theorem los (laws : SkolemLaws R q ops) (φ : Formula Ground) (ρ : Val Ground) :
    modelEval F ops R config φ ρ ↔ F.large (coordinateEval ops R q config φ ρ) := by
  induction φ generalizing ρ with
  | eq t s =>
    unfold coordinateEval
    simp only [modelEval,Formula.map,Formula.eval,ground_eval_cls,ground_eval_at ops R q config laws]
    exact class_eq F ops config _ _
  | mem t s =>
    unfold coordinateEval
    simp only [modelEval,Formula.map,Formula.eval,ground_eval_cls,ground_eval_at ops R q config laws]
    exact modelRel_cls F ops R config _ _
  | bot => exact ⟨False.elim,F.proper⟩
  | and p r hp hr => exact (and_congr (hp ρ) (hr ρ)).trans (F.large_and _ _).symm
  | or p r hp hr => exact (or_congr (hp ρ) (hr ρ)).trans (F.large_or _ _).symm
  | imp p r hp hr => exact (imp_congr (hp ρ) (hr ρ)).trans (F.large_imp _ _).symm
  | iff p r hp hr => exact (iff_congr (hp ρ) (hr ρ)).trans (F.large_iff _ _).symm
  | not p hp => exact (not_congr (hp ρ)).trans (F.large_not _).symm
  | ex n p hp => exact los_exists F ops R q config laws p n ρ hp
  | all n p hp =>
    classical
    have hn (σ : Val Ground) : modelEval F ops R config (.not p) σ ↔
        F.large (coordinateEval ops R q config (.not p) σ) :=
      (not_congr (hp σ)).trans (F.large_not _).symm
    have he := los_exists F ops R q config laws (.not p) n ρ hn
    have m : modelEval F ops R config (.all n p) ρ ↔ ¬ modelEval F ops R config (.ex n (.not p)) ρ := by
      simp [modelEval,Formula.map,Formula.eval]
    have c (i : I) : coordinateEval ops R q config (.all n p) ρ i ↔
        ¬ coordinateEval ops R q config (.ex n (.not p)) ρ i := by
      simp [coordinateEval,Formula.map,Formula.eval]
    exact m.trans ((not_congr he).trans ((F.large_not _).symm.trans (F.congr c).symm))

end TermModel
end
end Holmes.ModelTheory
