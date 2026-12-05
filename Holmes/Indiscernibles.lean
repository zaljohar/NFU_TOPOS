import Lean

namespace Holmes.ModelTheory

universe u v w

/-- Terms in a finitary functional signature with named generators. -/
inductive HullTerm (Symbol : Nat → Type v) (Name : Type u) where
  | generator (name : Name)
  | apply {n : Nat} (symbol : Symbol n) (args : Fin n → HullTerm Symbol Name)

namespace HullTerm

def rename {Symbol : Nat → Type v} {A B : Type u} (f : A → B) :
    HullTerm Symbol A → HullTerm Symbol B
  | .generator a => .generator (f a)
  | .apply s args => .apply s (fun i => rename f (args i))

def eval {Symbol : Nat → Type v} {Name : Type u} {U : Type w}
    (operations : ∀ {n}, Symbol n → (Fin n → U) → U) (generators : Name → U) :
    HullTerm Symbol Name → U
  | .generator a => generators a
  | .apply s args => operations s (fun i => eval operations generators (args i))

theorem eval_rename {Symbol : Nat → Type v} {A B : Type u} {U : Type w}
    (operations : ∀ {n}, Symbol n → (Fin n → U) → U) (f : A → B) (g : B → U)
    (t : HullTerm Symbol A) :
    (t.rename f).eval operations g = t.eval operations (fun a => g (f a)) := by
  induction t with
  | generator a => rfl
  | apply s args ih =>
    exact congrArg (operations s) (funext ih)

def Above {Symbol : Nat → Type v} (b : Int) : HullTerm Symbol Int → Prop
  | .generator i => b ≤ i
  | .apply _ args => ∀ i, Above b (args i)

theorem above_mono {Symbol : Nat → Type v} (t : HullTerm Symbol Int) {a b : Int}
    (h : a ≤ b) (ht : t.Above b) : t.Above a := by
  induction t with
  | generator i => exact Int.le_trans h ht
  | apply s args ih => exact fun i => ih i (ht i)

theorem exists_common_lower {n : Nat} {p : Fin n → Int} :
    ∃ b : Int, ∀ i, b ≤ p i := by
  induction n with
  | zero => exact ⟨0,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih (p := fun i => p i.succ)
    refine ⟨min b (p 0),fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · omega
    · have := hb j
      omega

theorem exists_lower {Symbol : Nat → Type v} (t : HullTerm Symbol Int) :
    ∃ b, t.Above b := by
  classical
  induction t with
  | generator i => exact ⟨i,Int.le_refl i⟩
  | apply s args ih =>
    let bounds (i : Fin _) := Classical.choose (ih i)
    obtain ⟨b,hb⟩ := exists_common_lower (p := bounds)
    exact ⟨b,fun i => (args i).above_mono (hb i) (Classical.choose_spec (ih i))⟩

/-- An integer-indexed term bounded below can be evaluated on an increasing
    consecutive enumeration of its indices. -/
theorem reindex {Symbol : Nat → Type v} {U : Type w}
    (operations : ∀ {n}, Symbol n → (Fin n → U) → U)
    (g : Int → U) (t : HullTerm Symbol Int) (b d : Int) (ht : t.Above b) :
    (t.rename (fun i => (i - b).toNat)).eval operations (fun n : Nat => g (b + (n : Int) + d)) =
      t.eval operations (fun i => g (i + d)) := by
  induction t with
  | generator i =>
    change g (b + ((i - b).toNat : Int) + d) = g (i + d)
    congr 1
    change b ≤ i at ht
    omega
  | apply s args ih =>
    exact congrArg (operations s) (funext fun i => ih i (ht i))

end HullTerm
section Shift

variable {Symbol : Nat → Type v} {U : Type u}
variable (operations : ∀ {n}, Symbol n → (Fin n → U) → U)
variable (R : U → U → Prop) (g : Int → U)

abbrev IndexedTerm := HullTerm Symbol Int

/-- The equality and relation instances needed from ordinary
    indiscernibility. Terms may use the source Skolem functions. -/
structure AtomicallyIndiscernible : Prop where
  equality : ∀ (t s : HullTerm Symbol Nat) (a b : Nat → Int),
    (∀ i j, i < j → a i < a j) → (∀ i j, i < j → b i < b j) →
      ((t.eval operations (fun i => g (a i)) = s.eval operations (fun i => g (a i))) ↔
      (t.eval operations (fun i => g (b i)) = s.eval operations (fun i => g (b i))))
  relation : ∀ (t s : HullTerm Symbol Nat) (a b : Nat → Int),
    (∀ i j, i < j → a i < a j) → (∀ i j, i < j → b i < b j) →
      (R (t.eval operations (fun i => g (a i))) (s.eval operations (fun i => g (a i))) ↔
      R (t.eval operations (fun i => g (b i))) (s.eval operations (fun i => g (b i))))

def shiftEval (d : Int) (t : IndexedTerm (Symbol := Symbol)) : U :=
  t.eval operations (fun i => g (i + d))

theorem shift_atoms (h : AtomicallyIndiscernible operations R g)
    (d e : Int) (t s : IndexedTerm (Symbol := Symbol)) :
    (shiftEval operations g d t = shiftEval operations g d s ↔
      shiftEval operations g e t = shiftEval operations g e s) ∧
    (R (shiftEval operations g d t) (shiftEval operations g d s) ↔
      R (shiftEval operations g e t) (shiftEval operations g e s)) := by
  obtain ⟨b,hb⟩ := t.exists_lower
  obtain ⟨c,hc⟩ := s.exists_lower
  let lo := min b c
  have ht : t.Above lo := t.above_mono (by dsimp [lo]; omega) hb
  have hs : s.Above lo := s.above_mono (by dsimp [lo]; omega) hc
  let t' := t.rename (fun i => (i - lo).toNat)
  let s' := s.rename (fun i => (i - lo).toNat)
  let a (i : Nat) := lo + (i : Int) + d
  let b' (i : Nat) := lo + (i : Int) + e
  have ha (i j : Nat) (hij : i < j) : a i < a j := by dsimp [a]; omega
  have hb' (i j : Nat) (hij : i < j) : b' i < b' j := by dsimp [b']; omega
  have heq := h.equality t' s' a b' ha hb'
  have hrel := h.relation t' s' a b' ha hb'
  change (_ = _ ↔ _ = _) at heq
  have ht₁ : t'.eval operations (fun i => g (a i)) = shiftEval operations g d t :=
    t.reindex operations g lo d ht
  have hs₁ : s'.eval operations (fun i => g (a i)) = shiftEval operations g d s :=
    s.reindex operations g lo d hs
  have ht₂ : t'.eval operations (fun i => g (b' i)) = shiftEval operations g e t :=
    t.reindex operations g lo e ht
  have hs₂ : s'.eval operations (fun i => g (b' i)) = shiftEval operations g e s :=
    s.reindex operations g lo e hs
  rw [ht₁,hs₁,ht₂,hs₂] at heq hrel
  exact ⟨heq,hrel⟩

abbrev TermHull := {x : U // ∃ t, shiftEval operations g 0 t = x}

def named (i : Int) : TermHull operations g :=
  ⟨g i,.generator i,by simp [shiftEval,HullTerm.eval]⟩

noncomputable def hullShift (d : Int) (x : TermHull operations g) : TermHull operations g :=
  let t := Classical.choose x.property
  ⟨shiftEval operations g d t,t.rename (· + d),by
    simp only [shiftEval,HullTerm.eval_rename,Int.add_zero]⟩

theorem hullShift_eval (h : AtomicallyIndiscernible operations R g)
    (d e : Int) (t : IndexedTerm (Symbol := Symbol)) :
    (hullShift operations g d
      ⟨shiftEval operations g e t,t.rename (· + e),by
        simp only [shiftEval,HullTerm.eval_rename,Int.add_zero]⟩).val =
      shiftEval operations g (d + e) t := by
  let x : TermHull operations g := ⟨shiftEval operations g e t,t.rename (· + e),by
    simp only [shiftEval,HullTerm.eval_rename,Int.add_zero]⟩
  let t₀ := Classical.choose x.property
  have h₀ : shiftEval operations g 0 t₀ = shiftEval operations g 0 (t.rename (· + e)) := by
    exact (Classical.choose_spec x.property).trans
      (by simp only [x,shiftEval,HullTerm.eval_rename,Int.add_zero])
  change shiftEval operations g d t₀ = _
  rw [((shift_atoms operations R g h 0 d t₀ (t.rename (· + e))).1).1 h₀]
  simp only [shiftEval,HullTerm.eval_rename]
  congr 1
  funext i
  congr 1
  omega

theorem hullShift_named (h : AtomicallyIndiscernible operations R g) (d i : Int) :
    hullShift operations g d (named operations g i) = named operations g (i + d) := by
  apply Subtype.ext
  have he := hullShift_eval operations R g h d 0 (.generator i)
  simpa [named,shiftEval,HullTerm.eval] using he

theorem hullShift_comp (h : AtomicallyIndiscernible operations R g)
    (d e : Int) (x : TermHull operations g) :
    hullShift operations g d (hullShift operations g e x) = hullShift operations g (d + e) x := by
  apply Subtype.ext
  exact hullShift_eval operations R g h d e (Classical.choose x.property)

theorem hullShift_zero (x : TermHull operations g) : hullShift operations g 0 x = x :=
  Subtype.ext (Classical.choose_spec x.property)

theorem hullShift_preserves (h : AtomicallyIndiscernible operations R g)
    (d : Int) (x y : TermHull operations g) :
    R (hullShift operations g d x).val (hullShift operations g d y).val ↔ R x.val y.val := by
  have he := (shift_atoms operations R g h d 0
    (Classical.choose x.property) (Classical.choose y.property)).2
  rw [Classical.choose_spec x.property,Classical.choose_spec y.property] at he
  exact he

theorem hullShift_inverse (h : AtomicallyIndiscernible operations R g)
    (d : Int) (x : TermHull operations g) :
    hullShift operations g (-d) (hullShift operations g d x) = x := by
  rw [hullShift_comp operations R g h,show -d + d = 0 by omega,hullShift_zero]

end Shift

end Holmes.ModelTheory
