import Lean

/-! First-order syntax for the recovered membership language.  Parameters are
actual elements; the pair term denotes the recovered Kuratowski pair.  No
comprehension over arbitrary Lean predicates is an axiom of this interface. -/
namespace Holmes
universe u

inductive Term (U : Type u) where
  | var : Nat → Term U
  | par : U → Term U
  | pair : Term U → Term U → Term U

inductive Formula (U : Type u) where
  | eq : Term U → Term U → Formula U
  | mem : Term U → Term U → Formula U
  | bot : Formula U
  | and : Formula U → Formula U → Formula U
  | or : Formula U → Formula U → Formula U
  | not : Formula U → Formula U
  | imp : Formula U → Formula U → Formula U
  | iff : Formula U → Formula U → Formula U
  | ex : Nat → Formula U → Formula U
  | all : Nat → Formula U → Formula U

abbrev Val (U : Type u) := Nat → U

def put {U : Type u} (v : Val U) (i : Nat) (x : U) : Val U :=
  fun k => if k = i then x else v k

def Term.eval {U : Type u} (p : U → U → U) (v : Val U) : Term U → U
  | .var i => v i
  | .par x => x
  | .pair a b => p (a.eval p v) (b.eval p v)

def Formula.eval {U : Type u} (E : U → U → Prop) (p : U → U → U)
    (v : Val U) : Formula U → Prop
  | .eq a b => a.eval p v = b.eval p v
  | .mem a b => E (a.eval p v) (b.eval p v)
  | .bot => False
  | .and a b => eval E p v a ∧ eval E p v b
  | .or a b => eval E p v a ∨ eval E p v b
  | .not a => ¬ eval E p v a
  | .imp a b => eval E p v a → eval E p v b
  | .iff a b => eval E p v a ↔ eval E p v b
  | .ex i a => ∃ x, eval E p (put v i x) a
  | .all i a => ∀ x, eval E p (put v i x) a

abbrev v {U : Type u} (i : Nat) : Term U := .var i
abbrev k {U : Type u} (x : U) : Term U := .par x
abbrev pairT {U : Type u} (a b : Term U) : Term U := .pair a b
abbrev edgeF {U : Type u} (g : U) (a b : Term U) : Formula U := .mem (.pair a b) (.par g)

structure Recovered (U : Type u) where
  E : U → U → Prop
  empty : U
  upair : U → U → U
  union : U → U
  power : U → U
  ext : ∀ {a b}, (∀ x, E x a ↔ E x b) → a = b
  mem_empty : ∀ x, ¬ E x empty
  mem_upair : ∀ x a b, E x (upair a b) ↔ x = a ∨ x = b
  mem_union : ∀ x a, E x (union a) ↔ ∃ b, E b a ∧ E x b
  mem_power : ∀ x a, E x (power a) ↔ ∀ y, E y x → E y a
  separation : ∀ (a : U) (φ : Formula U) (ρ : Val U), ∃ b, ∀ x,
    E x b ↔ E x a ∧ φ.eval E (fun y z => upair (upair y y) (upair y z)) (put ρ 0 x)

namespace Recovered
variable {U : Type u} (M : Recovered U)

def pair (a b : U) : U := M.upair (M.upair a a) (M.upair a b)
def single (a : U) : U := M.upair a a

theorem mem_single (x a : U) : M.E x (M.single a) ↔ x = a := by
  simp [single, M.mem_upair]

theorem pair_inj {a b c d : U} (h : M.pair a b = M.pair c d) : a = c ∧ b = d := by
  have hc : M.E (M.single c) (M.pair a b) := by
    rw [h]
    exact (M.mem_upair _ _ _).2 (Or.inl rfl)
  have ha : M.E a (M.single c) := by
    rcases (M.mem_upair _ _ _).1 hc with hs | hs
    · rw [hs]; exact (M.mem_upair _ _ _).2 (Or.inl rfl)
    · rw [hs]; exact (M.mem_upair _ _ _).2 (Or.inl rfl)
  have hac := (M.mem_single a c).1 ha
  subst c
  have hb : M.E (M.upair a b) (M.pair a d) := by
    rw [← h]; exact (M.mem_upair _ _ _).2 (Or.inr rfl)
  have hd : M.E (M.upair a d) (M.pair a b) := by
    rw [h]; exact (M.mem_upair _ _ _).2 (Or.inr rfl)
  refine ⟨rfl, ?_⟩
  rcases (M.mem_upair _ _ _).1 hb with hb' | hb'
  · have hba : b = a := by
      apply (M.mem_single b a).1
      rw [show M.single a = M.upair a b from hb'.symm]
      exact (M.mem_upair _ _ _).2 (Or.inr rfl)
    subst b
    rcases (M.mem_upair _ _ _).1 hd with hd' | hd'
    · have : M.E d (M.single a) := by
        rw [show M.single a = M.upair a d from hd'.symm]
        exact (M.mem_upair _ _ _).2 (Or.inr rfl)
      exact ((M.mem_single d a).1 this).symm
    · have : M.E d (M.single a) := by
        rw [show M.single a = M.upair a d from hd'.symm]
        exact (M.mem_upair _ _ _).2 (Or.inr rfl)
      exact ((M.mem_single d a).1 this).symm
  · have hb'' : M.E b (M.upair a d) := by
      rw [← hb']; exact (M.mem_upair _ _ _).2 (Or.inr rfl)
    rcases (M.mem_upair _ _ _).1 hb'' with hba | hbd
    · subst b
      have hd'' : M.E d (M.single a) := by
        rw [show M.single a = M.upair a d from hb']
        exact (M.mem_upair _ _ _).2 (Or.inr rfl)
      exact ((M.mem_single d a).1 hd'').symm
    · exact hbd

def Spec (a : U) (P : U → Prop) : Prop := ∀ x, M.E x a ↔ P x

theorem separate (a : U) (φ : Formula U) (P : U → Prop)
    (h : ∀ ρ : Val U, φ.eval M.E M.pair ρ ↔ P (ρ 0)) :
    ∃ b, M.Spec b (fun x => M.E x a ∧ P x) := by
  obtain ⟨b, hb⟩ := M.separation a φ (fun _ => M.empty)
  refine ⟨b, fun x => ?_⟩
  rw [hb x]
  change (M.E x a ∧ φ.eval M.E M.pair (put (fun _ => M.empty) 0 x)) ↔ _
  rw [h]
  simp [put]

theorem product_exists (a b : U) : ∃ c, M.Spec c (fun z =>
    ∃ x y, M.E x a ∧ M.E y b ∧ z = M.pair x y) := by
  let W := M.union (M.upair a b)
  let K := M.power (M.power W)
  have inside : ∀ x y, M.E x a → M.E y b → M.E (M.pair x y) K := by
    intro x y hx hy
    have hxW : M.E x W := (M.mem_union _ _).2 ⟨a, (M.mem_upair _ _ _).2 (Or.inl rfl), hx⟩
    have hyW : M.E y W := (M.mem_union _ _).2 ⟨b, (M.mem_upair _ _ _).2 (Or.inr rfl), hy⟩
    apply (M.mem_power _ _).2
    intro q hq
    apply (M.mem_power _ _).2
    intro z hz
    rcases (M.mem_upair _ _ _).1 hq with hq | hq
    · subst q
      rcases (M.mem_upair _ _ _).1 hz with h | h <;> subst z <;> exact hxW
    · subst q
      rcases (M.mem_upair _ _ _).1 hz with h | h
      · subst z; exact hxW
      · subst z; exact hyW
  let φ : Formula U := .ex 1 (.ex 2 (.and (.mem (v 1) (k a))
    (.and (.mem (v 2) (k b)) (.eq (v 0) (pairT (v 1) (v 2))))))
  obtain ⟨c, hc⟩ := M.separate K φ (fun z => ∃ x y, M.E x a ∧ M.E y b ∧ z = M.pair x y) (by
    intro ρ; simp [φ, Formula.eval, Term.eval, put])
  refine ⟨c, fun z => ?_⟩
  rw [hc z]
  constructor
  · exact And.right
  · rintro ⟨x, y, hx, hy, rfl⟩
    exact ⟨inside x y hx hy, x, y, hx, hy, rfl⟩

noncomputable def prod (a b : U) : U := Classical.choose (M.product_exists a b)
theorem prod_spec (a b : U) : M.Spec (M.prod a b) (fun z =>
    ∃ x y, M.E x a ∧ M.E y b ∧ z = M.pair x y) := Classical.choose_spec (M.product_exists a b)

theorem mem_prod (a b x y : U) : M.E (M.pair x y) (M.prod a b) ↔ M.E x a ∧ M.E y b := by
  rw [M.prod_spec a b]
  constructor
  · rintro ⟨i, j, hi, hj, he⟩
    obtain ⟨rfl, rfl⟩ := M.pair_inj he
    exact ⟨hi, hj⟩
  · rintro ⟨hx, hy⟩
    exact ⟨x, y, hx, hy, rfl⟩

def Edge (r x y : U) : Prop := M.E (M.pair x y) r

def GSpec (r : U) (P : U → U → Prop) : Prop :=
  M.Spec r (fun z => ∃ x y, z = M.pair x y ∧ P x y)

theorem edge_spec {r : U} {P : U → U → Prop} (h : M.GSpec r P) (x y : U) :
    M.Edge r x y ↔ P x y := by
  change M.E (M.pair x y) r ↔ _
  rw [h]
  constructor
  · rintro ⟨i, j, he, hp⟩
    obtain ⟨rfl, rfl⟩ := M.pair_inj he
    exact hp
  · intro hp; exact ⟨x, y, rfl, hp⟩

/-- Separation on a genuine internal Cartesian product, never on a Lean powerset. -/
theorem graph (a b : U) (φ : Formula U) (P : U → U → Prop)
    (h : ∀ ρ : Val U, φ.eval M.E M.pair ρ ↔ P (ρ 1) (ρ 2)) :
    ∃ r, M.GSpec r (fun x y => M.E x a ∧ M.E y b ∧ P x y) := by
  let ψ : Formula U := .ex 1 (.ex 2 (.and (.eq (v 0) (pairT (v 1) (v 2))) φ))
  obtain ⟨r, hr⟩ := M.separate (M.prod a b) ψ (fun z => ∃ x y, z = M.pair x y ∧ P x y) (by
    intro ρ; simp [ψ, Formula.eval, Term.eval, h, put])
  refine ⟨r, fun z => ?_⟩
  rw [hr z]
  constructor
  · rintro ⟨hz, x, y, rfl, hp⟩
    exact ⟨x, y, rfl, ((M.mem_prod a b x y).1 hz).1, ((M.mem_prod a b x y).1 hz).2, hp⟩
  · rintro ⟨x, y, rfl, hx, hy, hp⟩
    exact ⟨(M.mem_prod a b x y).2 ⟨hx, hy⟩, x, y, rfl, hp⟩
end Recovered
end Holmes
