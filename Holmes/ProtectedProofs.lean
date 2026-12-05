import Holmes.HenkinModel

/-! A parameter calculus with protected names. Only generalization is
restricted. In particular the original syntactic consistency predicate is
unchanged; erasing the protection yields an original Hilbert proof.
This module is a source draft, not a checked proof. -/
namespace Holmes.Syntactic.Protected
open Holmes.ModelTheory.ZCSourceSyntax.Relational

abbrev Protection := Nat → Prop

def ClosedOver (P : Protection) (p : F) : Prop :=
  ∀ i, i ∈ freeVars p → P i

def reserve (P : Protection) (c : Nat) : Protection := fun i => P i ∨ i = c

inductive Proof (P : Protection) (T : F → Prop) : F → Prop where
  | theory {p} : T p → Proof P T p
  | K (p q) : Proof P T (.imp p (.imp q p))
  | S (p q r) : Proof P T (.imp (.imp p (.imp q r)) (.imp (.imp p q) (.imp p r)))
  | classical (p) : Proof P T (.imp (.imp (.imp p .bot) .bot) p)
  | allDist (i) (p q) : Proof P T (.imp (.all i (.imp p q)) (.imp (.all i p) (.all i q)))
  | allVac (i) (p) : i ∉ freeVars p → Proof P T (.imp p (.all i p))
  | allInst (i j) (p) : Safe i j p → Proof P T (.imp (.all i p) (subst i j p))
  | eqRefl (i) : Proof P T (.eq i i)
  | eqSub (i j) (p) : Safe i j p → Proof P T (.imp (.eq i j) (.imp p (subst i j p)))
  | mp {p q} : Proof P T (.imp p q) → Proof P T p → Proof P T q
  | allIntro (i) {p} : ¬ P i → Proof P T p → Proof P T (.all i p)

def Consistent (P : Protection) (T : F → Prop) : Prop := ¬ Proof P T .bot

variable {P Q : Protection} {T T' : F → Prop}

theorem erase {p : F} (d : Proof P T p) : Derives T p := by
  induction d with
  | theory h => exact .theory h
  | K p q => exact .K p q
  | S p q r => exact .S p q r
  | classical p => exact .classical p
  | allDist i p q => exact .allDist i p q
  | allVac i p h => exact .allVac i p h
  | allInst i j p h => exact .allInst i j p h
  | eqRefl i => exact .eqRefl i
  | eqSub i j p h => exact .eqSub i j p h
  | mp _ _ hd he => exact .mp hd he
  | allIntro i _ _ ih => exact .allIntro i ih

theorem of_con (h : Con T) : Consistent P T := fun d => h (erase d)

/-- Fewer protected names and more axioms preserve derivability. -/
theorem transport (hP : ∀ i, Q i → P i) (hT : ∀ p, T p → T' p)
    {p : F} (d : Proof P T p) : Proof Q T' p := by
  induction d with
  | theory h => exact .theory (hT _ h)
  | K p q => exact .K p q
  | S p q r => exact .S p q r
  | classical p => exact .classical p
  | allDist i p q => exact .allDist i p q
  | allVac i p h => exact .allVac i p h
  | allInst i j p h => exact .allInst i j p h
  | eqRefl i => exact .eqRefl i
  | eqSub i j p h => exact .eqSub i j p h
  | mp _ _ hd he => exact .mp hd he
  | allIntro i hn _ ih => exact .allIntro i (fun hi => hn (hP i hi)) ih

theorem weaken {p : F} (h : ∀ q, T q → T' q) (d : Proof P T p) : Proof P T' p :=
  transport (fun _ h => h) h d

theorem protect_more (h : ∀ i, P i → Q i) (hc : Consistent P T) : Consistent Q T :=
  fun d => hc (transport h (fun _ h => h) d)

theorem idProof (P : Protection) (T : F → Prop) (p : F) : Proof P T (.imp p p) :=
  .mp (.mp (.S p (.imp p p) p) (.K p (.imp p p))) (.K p p)

theorem lift {q : F} (d : Proof P T q) (p : F) : Proof P T (.imp p q) :=
  .mp (.K q p) d

theorem impMP {p q r : F} (d : Proof P T (.imp p (.imp q r)))
    (e : Proof P T (.imp p q)) : Proof P T (.imp p r) :=
  .mp (.mp (.S p q r) d) e

theorem trans {p q r : F} (d : Proof P T (.imp p q)) (e : Proof P T (.imp q r)) :
    Proof P T (.imp p r) := impMP (lift e p) d

theorem genThrough {p q : F} (i : Nat) (hi : ¬ P i) (hf : i ∉ freeVars p)
    (d : Proof P T (.imp p q)) : Proof P T (.imp p (.all i q)) :=
  trans (.allVac i p hf) (.mp (.allDist i p q) (.allIntro i hi d))

theorem closed_neg {p : F} (hp : ClosedOver P p) : ClosedOver P (neg p) := by
  intro i hi
  exact hp i (by simpa [neg,freeVars] using hi)

theorem deduction {p q : F} (hp : ClosedOver P p)
    (d : Proof P (Extend T p) q) : Proof P T (.imp p q) := by
  induction d with
  | theory h =>
    rcases h with h | rfl
    · exact lift (.theory h) p
    · exact idProof P T _
  | K a b => exact lift (.K a b) p
  | S a b c => exact lift (.S a b c) p
  | classical a => exact lift (.classical a) p
  | allDist i a b => exact lift (.allDist i a b) p
  | allVac i a h => exact lift (.allVac i a h) p
  | allInst i j a h => exact lift (.allInst i j a h) p
  | eqRefl i => exact lift (.eqRefl i) p
  | eqSub i j a h => exact lift (.eqSub i j a h) p
  | mp _ _ hd he => exact impMP hd he
  | allIntro i hi _ ih => exact genThrough i hi (fun hf => hi (hp i hf)) ih

theorem decide_consistent {p : F} (h : Consistent P T) (hp : ClosedOver P p) :
    Consistent P (Extend T p) ∨ Consistent P (Extend T (neg p)) := by
  classical
  by_cases hc : Consistent P (Extend T p)
  · exact Or.inl hc
  · right
    intro d
    have dn : Proof P (Extend T p) .bot := Classical.byContradiction hc
    exact h (.mp (deduction (closed_neg hp) d) (deduction hp dn))

theorem safe_self (p : F) (i : Nat) : Safe i i p := by
  induction p with
  | eq | mem | set | bot => trivial
  | imp p q hp hq => exact ⟨hp,hq⟩
  | all k p ih =>
    by_cases h : k = i
    · exact Or.inl h
    · exact Or.inr ⟨h,ih⟩

theorem subst_self (p : F) (i : Nat) : subst i i p = p := by
  have rn (k : Nat) : replaceName i i k = k := by
    by_cases h : k = i <;> simp [replaceName,h]
  induction p with
  | eq | mem | set => simp [subst,rn]
  | bot => rfl
  | imp p q hp hq => simp [subst,hp,hq]
  | all k p ih => by_cases h : k = i <;> simp [subst,h,ih]

theorem subst_free (p : F) (i c k : Nat) (h : k ∈ freeVars (subst i c p)) :
    ∃ j, j ∈ freeVars p ∧ k = replaceName i c j := by
  induction p with
  | eq a b =>
    simp [subst,freeVars] at h
    rcases h with h | h
    · exact ⟨a,by simp [freeVars],h⟩
    · exact ⟨b,by simp [freeVars],h⟩
  | mem a b =>
    simp [subst,freeVars] at h
    rcases h with h | h
    · exact ⟨a,by simp [freeVars],h⟩
    · exact ⟨b,by simp [freeVars],h⟩
  | set a => exact ⟨a,by simp [freeVars],by simpa [subst,freeVars] using h⟩
  | bot => simp [subst,freeVars] at h
  | imp a b ha hb =>
    simp only [subst,freeVars,List.mem_append] at h
    rcases h with h | h
    · obtain ⟨j,hj,he⟩ := ha h; exact ⟨j,by simp [freeVars,hj],he⟩
    · obtain ⟨j,hj,he⟩ := hb h; exact ⟨j,by simp [freeVars,hj],he⟩
  | all a p ih =>
    by_cases e : a = i
    · subst a
      have hk : k ∈ freeVars p ∧ k ≠ i := by simpa [subst,freeVars] using h
      exact ⟨k,by simp [freeVars,hk.1,hk.2],by simp [replaceName,hk.2]⟩
    · have hk : k ∈ freeVars (subst i c p) ∧ k ≠ a := by simpa [subst,freeVars,e] using h
      obtain ⟨j,hj,he⟩ := ih hk.1
      have hj' : j ≠ a := by
        intro eq; subst j
        exact hk.2 (by simpa [replaceName,e] using he)
      exact ⟨j,by simp [freeVars,hj,hj'],he⟩

theorem closed_subst {p : F} {i c : Nat} (h : ClosedOver P (.all i p)) :
    ClosedOver (reserve P c) (subst i c p) := by
  intro k hk
  obtain ⟨j,hj,he⟩ := subst_free p i c k hk
  by_cases hji : j = i
  · right; simpa [replaceName,hji] using he
  · left
    have hk' : k = j := by simpa [replaceName,hji] using he
    rw [hk']
    exact h j (by simp [freeVars,hj,hji])

/-- A derived instantiation rule with a fresh parameter. This avoids the
reverse strict-Safe side condition, which fails for shadowed binders.
Use equality substitution in the forward direction on NOT p, then
reflexivity. Only c needs to be generalized in the auxiliary proof. -/
theorem uninstantiate {p : F} {i c : Nat} (hc : ¬ P c)
    (fresh : c ∉ freeVars p) (safe : Safe i c p)
    (d : Proof P T (.all c (subst i c p))) : Proof P T p := by
  let q := subst i c p
  let a : F := .all c q
  let Q : Protection := fun k => k ≠ c
  let T1 := Extend T a
  let T2 := Extend T1 (neg p)
  have ha : ClosedOver Q a := by
    intro k hk
    change k ∈ (freeVars q).filter (fun j => j != c) at hk
    simpa [Q] using (List.mem_filter.mp hk).2
  have hp : ClosedOver Q (neg p) := by
    apply closed_neg
    intro k hk he
    subst k
    exact fresh hk
  have da : Proof Q T2 a := .theory (Or.inl (Or.inr rfl))
  have dn : Proof Q T2 (neg p) := .theory (Or.inr rfl)
  have dq : Proof Q T2 q := by
    have dt := Proof.mp (.allInst c c q (safe_self q c)) da
    simpa only [subst_self] using dt
  have deq : Proof Q T2 (.imp (.eq i c) (.imp (neg p) (neg q))) := by
    exact .eqSub i c (neg p) (by exact ⟨safe,True.intro⟩)
  have d1 : Proof Q T2 (.imp (.eq i c) (neg q)) := impMP deq (lift dn (.eq i c))
  have d2 : Proof Q T2 (neg (.eq i c)) := impMP d1 (lift dq (.eq i c))
  have d3 : Proof Q T2 (.all c (neg (.eq i c))) := .allIntro c (fun h => h rfl) d2
  have d4 : Proof Q T2 (neg (.eq i i)) := by
    have dd := Proof.mp (.allInst c i (neg (.eq i c)) (by trivial)) d3
    by_cases he : i = c
    · subst c; simpa only [subst_self] using dd
    · simpa [neg,subst,replaceName,he] using dd
  have db : Proof Q T2 .bot := .mp d4 (.eqRefl i)
  have dp : Proof Q T1 p := .mp (.classical p) (deduction hp db)
  have di : Proof Q T (.imp a p) := deduction ha dp
  have di' : Proof P T (.imp a p) := transport (P := Q) (Q := P)
    (fun k hk => show k ≠ c from fun (he : k = c) => hc (he ▸ hk)) (fun _ h => h) di
  exact .mp di' d

/-- Fresh witness adjunction, in the ORIGINAL logical axiom basis, for
any body, including bodies that shadow i. There is no reverse Safe
hypothesis. The protected-name extension is necessary: unrestricted
universal generalization of the new witness would be unsound. -/
theorem fresh_witness {p : F} {i c : Nat}
    (h : Consistent P T) (hi : ¬ P i) (hc : ¬ P c)
    (fresh : c ∉ freeVars p) (safe : Safe i c p)
    (closed : ClosedOver P (.all i p))
    (negative : Proof P T (neg (.all i p))) :
    Consistent (reserve P c) (Extend T (neg (subst i c p))) := by
  intro db
  have dn : Proof (reserve P c) T (neg (neg (subst i c p))) :=
    deduction (closed_neg (closed_subst closed)) db
  have dq : Proof (reserve P c) T (subst i c p) := .mp (.classical _) dn
  have dq' : Proof P T (subst i c p) := transport (fun _ h => Or.inl h) (fun _ h => h) dq
  have dall : Proof P T (.all c (subst i c p)) := .allIntro c hc dq'
  have dp := uninstantiate hc fresh safe dall
  exact h (.mp negative (.allIntro i hi dp))

end Holmes.Syntactic.Protected
