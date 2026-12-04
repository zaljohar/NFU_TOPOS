import NFUETCS

namespace NFUETCS.Audit

universe u
variable {U : Type u}

-- Binding uses both the type index and the numeric variable name.
theorem lookup_bound (env : Val U) (t name : Nat) (x : U) :
    put env t name x t name = x := by
  simp [put]

theorem lookup_other (env : Val U) (t name s other : Nat) (x : U)
    (h : ¬ (s = t ∧ other = name)) : put env t name x s other = env s other := by
  simp [put, h]

theorem lookup_shadowed (env : Val U) (t name : Nat) (x y : U) :
    put (put env t name x) t name y = put env t name y := by
  funext s other
  by_cases h : s = t ∧ other = name <;> simp [put, h]

-- Erasure retains each variable's lexical identity while dropping type
-- constraints from the first-order term and formula constructors.
inductive FirstTerm (U : Type u) where
  | var : Nat × Nat → FirstTerm U
  | param : U → FirstTerm U
  | pair : FirstTerm U → FirstTerm U → FirstTerm U

def FirstTerm.eval (L : Lang U) (env : Val U) : FirstTerm U → U
  | .var (t, name) => env t name
  | .param x => x
  | .pair a b => L.pair (eval L env a) (eval L env b)

def eraseTerm : {t : Nat} → Term U t → FirstTerm U
  | t, .var name => .var (t, name)
  | _, .param x => .param x
  | _, .pair a b => .pair (eraseTerm a) (eraseTerm b)

@[simp] theorem eraseTerm_eval (L : Lang U) (env : Val U) {t : Nat} (p : Term U t) :
    (eraseTerm p).eval L env = p.eval L env := by
  induction p <;> simp_all [eraseTerm, FirstTerm.eval, Term.eval]

inductive FirstFormula (U : Type u) where
  | equal : FirstTerm U → FirstTerm U → FirstFormula U
  | member : FirstTerm U → FirstTerm U → FirstFormula U
  | seth : FirstTerm U → FirstFormula U
  | bot : FirstFormula U
  | conj : FirstFormula U → FirstFormula U → FirstFormula U
  | disj : FirstFormula U → FirstFormula U → FirstFormula U
  | neg : FirstFormula U → FirstFormula U
  | impl : FirstFormula U → FirstFormula U → FirstFormula U
  | bi : FirstFormula U → FirstFormula U → FirstFormula U
  | existsE : Nat × Nat → FirstFormula U → FirstFormula U
  | forallE : Nat × Nat → FirstFormula U → FirstFormula U

def FirstFormula.eval (L : Lang U) (env : Val U) : FirstFormula U → Prop
  | .equal a b => a.eval L env = b.eval L env
  | .member a b => L.mem (a.eval L env) (b.eval L env)
  | .seth a => L.isSet (a.eval L env)
  | .bot => False
  | .conj a b => eval L env a ∧ eval L env b
  | .disj a b => eval L env a ∨ eval L env b
  | .neg a => ¬ eval L env a
  | .impl a b => eval L env a → eval L env b
  | .bi a b => eval L env a ↔ eval L env b
  | .existsE (t, name) p => ∃ x, eval L (put env t name x) p
  | .forallE (t, name) p => ∀ x, eval L (put env t name x) p

def eraseFormula : Formula U → FirstFormula U
  | .equal a b => .equal (eraseTerm a) (eraseTerm b)
  | .member a b => .member (eraseTerm a) (eraseTerm b)
  | .seth a => .seth (eraseTerm a)
  | .bot => .bot
  | .conj a b => .conj (eraseFormula a) (eraseFormula b)
  | .disj a b => .disj (eraseFormula a) (eraseFormula b)
  | .neg a => .neg (eraseFormula a)
  | .impl a b => .impl (eraseFormula a) (eraseFormula b)
  | .bi a b => .bi (eraseFormula a) (eraseFormula b)
  | .existsE t name p => .existsE (t, name) (eraseFormula p)
  | .forallE t name p => .forallE (t, name) (eraseFormula p)

theorem eraseFormula_eval (L : Lang U) (env : Val U) (p : Formula U) :
    (eraseFormula p).eval L env ↔ p.eval L env := by
  induction p generalizing env <;> simp_all [eraseFormula, FirstFormula.eval, Formula.eval]

-- The induction property ranges over internal sets. The recursor is an
-- internal set-coded graph, with uniqueness as equality in the model.
theorem induction_and_recursion (M : Theory U) :
    ∃ n z s, M.Obj n ∧ M.mem z n ∧ M.MapOn n n s ∧ M.Inj s ∧
      (∀ x, ¬ M.Edge s x z) ∧
      (∀ i, M.isSet i → M.Sub i n → M.mem z i →
        (∀ x y, M.mem x i → M.Edge s x y → M.mem y i) → M.Sub n i) ∧
      (∀ a a0 f, M.Obj a → M.mem a0 a → M.MapOn a a f →
        ∃ r, M.Recursor n z s a a0 f r ∧ ∀ h, M.Recursor n z s a a0 f h → h = r) := by
  obtain ⟨n,z,s,pn⟩ := M.peano_object
  exact ⟨n,z,s,pn.obj,pn.zero,pn.succ,pn.inj,pn.no_pred,pn.induction,
    fun _ _ _ _ ha0 fm => M.recursion pn ha0 fm⟩

theorem conditional_endpoint (M : Theory U) :
    ((∀ a b g, M.isSet a → M.isSet b → M.MapOn a b g → M.Surj b g →
      ∃ r, M.SectionOf a b g r) ↔ M.FourProperties) :=
  M.four_properties_iff_choice.symm

end NFUETCS.Audit

#print axioms NFUETCS.Audit.lookup_bound
#print axioms NFUETCS.Audit.lookup_other
#print axioms NFUETCS.Audit.lookup_shadowed
#print axioms NFUETCS.Audit.induction_and_recursion
#print axioms NFUETCS.Audit.conditional_endpoint
#print axioms NFUETCS.Audit.eraseTerm_eval
#print axioms NFUETCS.Audit.eraseFormula_eval
