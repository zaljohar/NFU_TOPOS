import NFUTopos.Specification

namespace NFUTopos
universe u

namespace Term

def rename (f : Nat → Nat) : Term → Term
  | .var i => .var (f i)
  | .pair a b => .pair (a.rename f) (b.rename f)

theorem eval_rename {U : Type u} (N : Signature U) (v : Nat → U)
    (f : Nat → Nat) (t : Term) :
    (t.rename f).eval N v = t.eval N (v ∘ f) := by
  induction t with
  | var i => rfl
  | pair a b ha hb => simp [rename, eval, ha, hb]

end Term

namespace Formula

def binders : Formula → List Nat
  | .all i p => i :: p.binders
  | .imp p q => p.binders ++ q.binders
  | _ => []

/-- The renaming environment maps occurrences according to their current scope.
    Free names initially use even indices. Each binder gets a fresh odd index. -/
def freshen (f : Nat → Nat) (n : Nat) : Formula → Formula
  | .eq a b => .eq (a.rename f) (b.rename f)
  | .mem a b => .mem (a.rename f) (b.rename f)
  | .isSet a => .isSet (a.rename f)
  | .bot => .bot
  | .imp p q => .imp (p.freshen f n) (q.freshen f (n + p.binders.length))
  | .all i p => .all (2*n+1) (p.freshen (update f i (2*n+1)) (n+1))

theorem freshen_binders (p : Formula) (f : Nat → Nat) (n : Nat) :
    (p.freshen f n).binders = List.range' (2*n+1) p.binders.length 2 := by
  induction p generalizing f n with
  | eq | mem | isSet | bot => rfl
  | imp p q hp hq =>
    simp only [freshen, binders, List.length_append, hp, hq]
    rw [show 2*(n+p.binders.length)+1 = 2*n+1+2*p.binders.length by omega,
      List.range'_append]
  | all i p hp =>
    simp only [freshen, binders, List.length_cons, List.range'_succ, hp]
    congr 2

theorem eval_freshen {U : Type u} (N : Signature U) (p : Formula)
    (v : Nat → U) (f : Nat → Nat) (n : Nat)
    (hf : ∀ i k, n ≤ k → f i ≠ 2*k+1) :
    (p.freshen f n).eval N v ↔ p.eval N (v ∘ f) := by
  induction p generalizing v f n with
  | eq a b => simp [freshen, eval, Term.eval_rename]
  | mem a b => simp [freshen, eval, Term.eval_rename]
  | isSet a => simp [freshen, eval, Term.eval_rename]
  | bot => rfl
  | imp p q hp hq =>
    simp only [freshen, eval, hp v f n hf,
      hq v f (n+p.binders.length) (fun i k hk => hf i k (by omega))]
  | all i p hp =>
    have hnext (j k : Nat) (hk : n+1 ≤ k) :
        update f i (2*n+1) j ≠ 2*k+1 := by
      by_cases hj : j = i
      · simp only [update, hj, ite_true]
        omega
      · simpa [update, hj] using hf j k (by omega)
    have hval (x : U) :
        update v (2*n+1) x ∘ update f i (2*n+1) = update (v ∘ f) i x := by
      funext j
      by_cases hj : j = i
      · simp [update, hj]
      · simp [update, hj, hf j n (Nat.le_refl n)]
    simp only [freshen, eval, hp _ _ _ hnext, hval]

/-- Simultaneous alpha-renaming, including when a quantifier shadows a name
    that was free or bound at another occurrence. -/
theorem freshen_even {U : Type u} (N : Signature U) (p : Formula) (v : Nat → U) :
    let q := p.freshen (fun i => 2*i) 0
    q.binders.Nodup ∧ (q.eval N v ↔ p.eval N (fun i => v (2*i))) := by
  dsimp only
  constructor
  · rw [freshen_binders]
    exact List.nodup_range' 2
  · exact eval_freshen N p v _ _ (fun i k _ => by omega)

end Formula
end NFUTopos
