import NFUTopos.CategoryLemmas

/- Concrete comprehension instances for the categorical construction. Every
   instance below is an ordinary NFU formula with an explicit stratification. -/
namespace NFUTopos
universe u
namespace Formula

def neg (p : Formula) : Formula := .imp p .bot
def con (p q : Formula) : Formula := neg (.imp p (neg q))
def dis (p q : Formula) : Formula := .imp (neg p) q
def ex (i : Nat) (p : Formula) : Formula := neg (.all i (neg p))

@[simp] theorem eval_neg {U : Type u} (N : Signature U) (v : Nat → U) (p : Formula) :
    (neg p).eval N v ↔ ¬ p.eval N v := Iff.rfl
@[simp] theorem eval_con {U : Type u} (N : Signature U) (v : Nat → U) (p q : Formula) :
    (con p q).eval N v ↔ p.eval N v ∧ q.eval N v := by
  classical
  change (¬ (p.eval N v → ¬ q.eval N v)) ↔ _
  constructor
  · intro h
    exact ⟨Classical.byContradiction (fun hp => h (fun hpp => False.elim (hp hpp))),
      Classical.byContradiction (fun hq => h (fun _ => hq))⟩
  · intro h hn
    exact hn h.1 h.2
@[simp] theorem eval_dis {U : Type u} (N : Signature U) (v : Nat → U) (p q : Formula) :
    (dis p q).eval N v ↔ p.eval N v ∨ q.eval N v := by
  classical
  change (¬ p.eval N v → q.eval N v) ↔ _
  constructor
  · intro h
    by_cases hp : p.eval N v
    · exact Or.inl hp
    · exact Or.inr (h hp)
  · intro h hp
    exact h.elim (fun hh => False.elim (hp hh)) id
@[simp] theorem eval_ex {U : Type u} (N : Signature U) (v : Nat → U) (i : Nat) (p : Formula) :
    (ex i p).eval N v ↔ ∃ x : U, p.eval N (update v i x) := by
  classical
  change (¬ ∀ x : U, ¬ p.eval N (update v i x)) ↔ _
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    exact h (fun x hx => hn ⟨x,hx⟩)
  · rintro ⟨x,hx⟩ h
    exact h x hx
end Formula

namespace Expansion
namespace Instances
variable {U : Type u} {N : Expansion U} (h : N.Axioms)

include h in
theorem empty_instance  :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ ¬ (z = z) := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.neg (Formula.eq (.var 0) (.var 0)))
    (fun i => 0)
    (fun i => d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

include h in
theorem singleton_instance (a : U) :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ z = a := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.eq (.var 0) (.var 1))
    (fun i => 0)
    (fun i => if i = 1 then a else d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

include h in
theorem two_instance (a b : U) :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ (z = a ∨ z = b) := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.dis (Formula.eq (.var 0) (.var 1)) (Formula.eq (.var 0) (.var 2)))
    (fun i => 0)
    (fun i => if i = 1 then a else if i = 2 then b else d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

include h in
theorem encode_instance (r lA lB : U) :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ (∃ a : U, (∃ b : U, (∃ u : U, (∃ w : U, (N.mem (N.pair a b) r ∧ (N.mem (N.pair a u) lA ∧ (N.mem (N.pair b w) lB ∧ z = (N.pair u w)))))))) := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.ex 4 (Formula.ex 5 (Formula.ex 6 (Formula.ex 7 (Formula.con (Formula.mem (.pair (.var 4) (.var 5)) (.var 1)) (Formula.con (Formula.mem (.pair (.var 4) (.var 6)) (.var 2)) (Formula.con (Formula.mem (.pair (.var 5) (.var 7)) (.var 3)) (Formula.eq (.var 0) (.pair (.var 6) (.var 7))))))))))
    (fun i => if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 1 else 0)
    (fun i => if i = 1 then r else if i = 2 then lA else if i = 3 then lB else d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

include h in
theorem decode_instance (g lA lB : U) :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ (∃ a : U, (∃ b : U, (∃ u : U, (∃ w : U, (N.mem (N.pair u w) g ∧ (N.mem (N.pair a u) lA ∧ (N.mem (N.pair b w) lB ∧ z = (N.pair a b)))))))) := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.ex 4 (Formula.ex 5 (Formula.ex 6 (Formula.ex 7 (Formula.con (Formula.mem (.pair (.var 6) (.var 7)) (.var 1)) (Formula.con (Formula.mem (.pair (.var 4) (.var 6)) (.var 2)) (Formula.con (Formula.mem (.pair (.var 5) (.var 7)) (.var 3)) (Formula.eq (.var 0) (.pair (.var 4) (.var 5))))))))))
    (fun i => if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 1 else 0)
    (fun i => if i = 1 then g else if i = 2 then lA else if i = 3 then lB else d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

include h in
theorem id_instance (A : U) :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ (∃ a : U, (N.mem a A ∧ z = (N.pair a a))) := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.ex 2 (Formula.con (Formula.mem (.var 2) (.var 1)) (Formula.eq (.var 0) (.pair (.var 2) (.var 2)))))
    (fun i => if i = 1 then 1 else 0)
    (fun i => if i = 1 then A else d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

include h in
theorem comp_instance (f g : U) :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ (∃ a : U, (∃ b : U, (∃ c : U, (N.mem (N.pair a b) f ∧ (N.mem (N.pair b c) g ∧ z = (N.pair a c)))))) := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.ex 3 (Formula.ex 4 (Formula.ex 5 (Formula.con (Formula.mem (.pair (.var 3) (.var 4)) (.var 1)) (Formula.con (Formula.mem (.pair (.var 4) (.var 5)) (.var 2)) (Formula.eq (.var 0) (.pair (.var 3) (.var 5))))))))
    (fun i => if i = 1 then 1 else if i = 2 then 1 else 0)
    (fun i => if i = 1 then f else if i = 2 then g else d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

include h in
theorem constant_instance (A c : U) :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ (∃ a : U, (N.mem a A ∧ z = (N.pair a c))) := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.ex 3 (Formula.con (Formula.mem (.var 3) (.var 1)) (Formula.eq (.var 0) (.pair (.var 3) (.var 2)))))
    (fun i => if i = 1 then 1 else 0)
    (fun i => if i = 1 then A else if i = 2 then c else d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

include h in
theorem prod_instance (lA lB : U) :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ (∃ a : U, (∃ b : U, (∃ u : U, (∃ w : U, (N.mem (N.pair a u) lA ∧ (N.mem (N.pair b w) lB ∧ z = (N.pair u w))))))) := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.ex 3 (Formula.ex 4 (Formula.ex 5 (Formula.ex 6 (Formula.con (Formula.mem (.pair (.var 3) (.var 5)) (.var 1)) (Formula.con (Formula.mem (.pair (.var 4) (.var 6)) (.var 2)) (Formula.eq (.var 0) (.pair (.var 5) (.var 6)))))))))
    (fun i => if i = 1 then 1 else if i = 2 then 1 else 0)
    (fun i => if i = 1 then lA else if i = 2 then lB else d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

include h in
theorem fst_instance (lA lB : U) :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ (∃ a : U, (∃ b : U, (∃ u : U, (∃ w : U, (N.mem (N.pair a u) lA ∧ (N.mem (N.pair b w) lB ∧ z = (N.pair (N.pair u w) a))))))) := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.ex 3 (Formula.ex 4 (Formula.ex 5 (Formula.ex 6 (Formula.con (Formula.mem (.pair (.var 3) (.var 5)) (.var 1)) (Formula.con (Formula.mem (.pair (.var 4) (.var 6)) (.var 2)) (Formula.eq (.var 0) (.pair (.pair (.var 5) (.var 6)) (.var 3)))))))))
    (fun i => if i = 1 then 1 else if i = 2 then 1 else 0)
    (fun i => if i = 1 then lA else if i = 2 then lB else d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

include h in
theorem snd_instance (lA lB : U) :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ (∃ a : U, (∃ b : U, (∃ u : U, (∃ w : U, (N.mem (N.pair a u) lA ∧ (N.mem (N.pair b w) lB ∧ z = (N.pair (N.pair u w) b))))))) := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.ex 3 (Formula.ex 4 (Formula.ex 5 (Formula.ex 6 (Formula.con (Formula.mem (.pair (.var 3) (.var 5)) (.var 1)) (Formula.con (Formula.mem (.pair (.var 4) (.var 6)) (.var 2)) (Formula.eq (.var 0) (.pair (.pair (.var 5) (.var 6)) (.var 4)))))))))
    (fun i => if i = 1 then 1 else if i = 2 then 1 else 0)
    (fun i => if i = 1 then lA else if i = 2 then lB else d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

include h in
theorem pairing_instance (f g lA lB : U) :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ (∃ x : U, (∃ a : U, (∃ b : U, (∃ u : U, (∃ w : U, (N.mem (N.pair x a) f ∧ (N.mem (N.pair x b) g ∧ (N.mem (N.pair a u) lA ∧ (N.mem (N.pair b w) lB ∧ z = (N.pair x (N.pair u w))))))))))) := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.ex 5 (Formula.ex 6 (Formula.ex 7 (Formula.ex 8 (Formula.ex 9 (Formula.con (Formula.mem (.pair (.var 5) (.var 6)) (.var 1)) (Formula.con (Formula.mem (.pair (.var 5) (.var 7)) (.var 2)) (Formula.con (Formula.mem (.pair (.var 6) (.var 8)) (.var 3)) (Formula.con (Formula.mem (.pair (.var 7) (.var 9)) (.var 4)) (Formula.eq (.var 0) (.pair (.var 5) (.pair (.var 8) (.var 9)))))))))))))
    (fun i => if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 1 else if i = 4 then 1 else 0)
    (fun i => if i = 1 then f else if i = 2 then g else if i = 3 then lA else if i = 4 then lB else d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

include h in
theorem mediator_instance (f g p1 p2 : U) :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ (∃ x : U, (∃ w : U, (∃ a : U, (∃ b : U, (N.mem (N.pair x a) f ∧ (N.mem (N.pair x b) g ∧ (N.mem (N.pair w a) p1 ∧ (N.mem (N.pair w b) p2 ∧ z = (N.pair x w))))))))) := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.ex 5 (Formula.ex 6 (Formula.ex 7 (Formula.ex 8 (Formula.con (Formula.mem (.pair (.var 5) (.var 7)) (.var 1)) (Formula.con (Formula.mem (.pair (.var 5) (.var 8)) (.var 2)) (Formula.con (Formula.mem (.pair (.var 6) (.var 7)) (.var 3)) (Formula.con (Formula.mem (.pair (.var 6) (.var 8)) (.var 4)) (Formula.eq (.var 0) (.pair (.var 5) (.var 6)))))))))))
    (fun i => if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 1 else if i = 4 then 1 else 0)
    (fun i => if i = 1 then f else if i = 2 then g else if i = 3 then p1 else if i = 4 then p2 else d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

include h in
theorem equalizer_instance (A f g : U) :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ (N.mem z A ∧ (∃ b : U, (N.mem (N.pair z b) f ∧ N.mem (N.pair z b) g))) := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.con (Formula.mem (.var 0) (.var 1)) (Formula.ex 4 (Formula.con (Formula.mem (.pair (.var 0) (.var 4)) (.var 2)) (Formula.mem (.pair (.var 0) (.var 4)) (.var 3)))))
    (fun i => if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 1 else 0)
    (fun i => if i = 1 then A else if i = 2 then f else if i = 3 then g else d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

include h in
theorem inverse_image_instance (f g : U) :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ (∃ x : U, (∃ b : U, (∃ a : U, (N.mem (N.pair x a) f ∧ (N.mem (N.pair b a) g ∧ z = (N.pair x b)))))) := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.ex 3 (Formula.ex 4 (Formula.ex 5 (Formula.con (Formula.mem (.pair (.var 3) (.var 5)) (.var 1)) (Formula.con (Formula.mem (.pair (.var 4) (.var 5)) (.var 2)) (Formula.eq (.var 0) (.pair (.var 3) (.var 4))))))))
    (fun i => if i = 1 then 1 else if i = 2 then 1 else 0)
    (fun i => if i = 1 then f else if i = 2 then g else d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

include h in
theorem mono_diag_instance (A R m : U) :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ (N.mem z A ∧ (∃ e : U, (N.mem (N.pair e z) m ∧ ¬ (N.mem (N.pair e z) R)))) := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.con (Formula.mem (.var 0) (.var 1)) (Formula.ex 4 (Formula.con (Formula.mem (.pair (.var 4) (.var 0)) (.var 3)) (Formula.neg (Formula.mem (.pair (.var 4) (.var 0)) (.var 2))))))
    (fun i => if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 1 else 0)
    (fun i => if i = 1 then A else if i = 2 then R else if i = 3 then m else d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

include h in
theorem diagonal_instance (A R g : U) :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ (N.mem z A ∧ ¬ ((∃ e : U, (N.mem (N.pair z e) g ∧ N.mem (N.pair e z) R)))) := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.con (Formula.mem (.var 0) (.var 1)) (Formula.neg (Formula.ex 4 (Formula.con (Formula.mem (.pair (.var 0) (.var 4)) (.var 3)) (Formula.mem (.pair (.var 4) (.var 0)) (.var 2))))))
    (fun i => if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 1 else 0)
    (fun i => if i = 1 then A else if i = 2 then R else if i = 3 then g else d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

include h in
theorem characteristic_instance (A r yes no : U) :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ (∃ a : U, (N.mem a A ∧ (((∃ b : U, N.mem (N.pair b a) r) ∧ z = (N.pair a yes)) ∨ (¬ ((∃ b : U, N.mem (N.pair b a) r)) ∧ z = (N.pair a no))))) := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.ex 5 (Formula.con (Formula.mem (.var 5) (.var 1)) (Formula.dis (Formula.con (Formula.ex 6 (Formula.mem (.pair (.var 6) (.var 5)) (.var 2))) (Formula.eq (.var 0) (.pair (.var 5) (.var 3)))) (Formula.con (Formula.neg (Formula.ex 6 (Formula.mem (.pair (.var 6) (.var 5)) (.var 2)))) (Formula.eq (.var 0) (.pair (.var 5) (.var 4)))))))
    (fun i => if i = 1 then 1 else if i = 2 then 1 else 0)
    (fun i => if i = 1 then A else if i = 2 then r else if i = 3 then yes else if i = 4 then no else d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

include h in
theorem functional_instance (A B E0 p1 p2 R : U) :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ (N.mem z E0 ∧ (∀ a : U, (N.mem a A → (∃ b : U, (N.mem b B ∧ ((∃ p : U, (N.mem (N.pair p a) p1 ∧ (N.mem (N.pair p b) p2 ∧ N.mem (N.pair z p) R))) ∧ (∀ c : U, ((N.mem c B ∧ (∃ pprime : U, (N.mem (N.pair pprime a) p1 ∧ (N.mem (N.pair pprime c) p2 ∧ N.mem (N.pair z pprime) R)))) → c = b)))))))) := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.con (Formula.mem (.var 0) (.var 3)) (Formula.all 7 (Formula.imp (Formula.mem (.var 7) (.var 1)) (Formula.ex 8 (Formula.con (Formula.mem (.var 8) (.var 2)) (Formula.con (Formula.ex 9 (Formula.con (Formula.mem (.pair (.var 9) (.var 7)) (.var 4)) (Formula.con (Formula.mem (.pair (.var 9) (.var 8)) (.var 5)) (Formula.mem (.pair (.var 0) (.var 9)) (.var 6))))) (Formula.all 10 (Formula.imp (Formula.con (Formula.mem (.var 10) (.var 2)) (Formula.ex 11 (Formula.con (Formula.mem (.pair (.var 11) (.var 7)) (.var 4)) (Formula.con (Formula.mem (.pair (.var 11) (.var 10)) (.var 5)) (Formula.mem (.pair (.var 0) (.var 11)) (.var 6)))))) (Formula.eq (.var 10) (.var 8))))))))))
    (fun i => if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 1 else if i = 4 then 1 else if i = 5 then 1 else if i = 6 then 1 else 0)
    (fun i => if i = 1 then A else if i = 2 then B else if i = 3 then E0 else if i = 4 then p1 else if i = 5 then p2 else if i = 6 then R else d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

include h in
theorem evaluation_instance (r s p1 p2 R : U) :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ (∃ q : U, (∃ e : U, (∃ a : U, (∃ b : U, (N.mem (N.pair q e) r ∧ (N.mem (N.pair q a) s ∧ ((∃ p : U, (N.mem (N.pair p a) p1 ∧ (N.mem (N.pair p b) p2 ∧ N.mem (N.pair e p) R))) ∧ z = (N.pair q b)))))))) := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.ex 6 (Formula.ex 7 (Formula.ex 8 (Formula.ex 9 (Formula.con (Formula.mem (.pair (.var 6) (.var 7)) (.var 1)) (Formula.con (Formula.mem (.pair (.var 6) (.var 8)) (.var 2)) (Formula.con (Formula.ex 10 (Formula.con (Formula.mem (.pair (.var 10) (.var 8)) (.var 3)) (Formula.con (Formula.mem (.pair (.var 10) (.var 9)) (.var 4)) (Formula.mem (.pair (.var 7) (.var 10)) (.var 5))))) (Formula.eq (.var 0) (.pair (.var 6) (.var 9))))))))))
    (fun i => if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 1 else if i = 4 then 1 else if i = 5 then 1 else 0)
    (fun i => if i = 1 then r else if i = 2 then s else if i = 3 then p1 else if i = 4 then p2 else if i = 5 then R else d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

include h in
theorem section_instance (P p1 p2 r s f x : U) :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ (N.mem z P ∧ (∃ a : U, (∃ b : U, (∃ q : U, (N.mem (N.pair z a) p1 ∧ (N.mem (N.pair z b) p2 ∧ (N.mem (N.pair q x) r ∧ (N.mem (N.pair q a) s ∧ N.mem (N.pair q b) f)))))))) := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.con (Formula.mem (.var 0) (.var 1)) (Formula.ex 8 (Formula.ex 9 (Formula.ex 10 (Formula.con (Formula.mem (.pair (.var 0) (.var 8)) (.var 2)) (Formula.con (Formula.mem (.pair (.var 0) (.var 9)) (.var 3)) (Formula.con (Formula.mem (.pair (.var 10) (.var 7)) (.var 4)) (Formula.con (Formula.mem (.pair (.var 10) (.var 8)) (.var 5)) (Formula.mem (.pair (.var 10) (.var 9)) (.var 6))))))))))
    (fun i => if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 1 else if i = 4 then 1 else if i = 5 then 1 else if i = 6 then 1 else 0)
    (fun i => if i = 1 then P else if i = 2 then p1 else if i = 3 then p2 else if i = 4 then r else if i = 5 then s else if i = 6 then f else if i = 7 then x else d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

include h in
theorem curry_instance (X E P p1 p2 r s f R : U) :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ (∃ x : U, (∃ e : U, (N.mem x X ∧ (N.mem e E ∧ ((∀ p : U, (N.mem p P → ((N.mem (N.pair e p) R → (∃ a : U, (∃ b : U, (∃ q : U, (N.mem (N.pair p a) p1 ∧ (N.mem (N.pair p b) p2 ∧ (N.mem (N.pair q x) r ∧ (N.mem (N.pair q a) s ∧ N.mem (N.pair q b) f)))))))) ∧ ((∃ a : U, (∃ b : U, (∃ q : U, (N.mem (N.pair p a) p1 ∧ (N.mem (N.pair p b) p2 ∧ (N.mem (N.pair q x) r ∧ (N.mem (N.pair q a) s ∧ N.mem (N.pair q b) f))))))) → N.mem (N.pair e p) R)))) ∧ z = (N.pair x e)))))) := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.ex 10 (Formula.ex 11 (Formula.con (Formula.mem (.var 10) (.var 1)) (Formula.con (Formula.mem (.var 11) (.var 2)) (Formula.con (Formula.all 12 (Formula.imp (Formula.mem (.var 12) (.var 3)) (Formula.con (Formula.imp (Formula.mem (.pair (.var 11) (.var 12)) (.var 9)) (Formula.ex 13 (Formula.ex 14 (Formula.ex 15 (Formula.con (Formula.mem (.pair (.var 12) (.var 13)) (.var 4)) (Formula.con (Formula.mem (.pair (.var 12) (.var 14)) (.var 5)) (Formula.con (Formula.mem (.pair (.var 15) (.var 10)) (.var 6)) (Formula.con (Formula.mem (.pair (.var 15) (.var 13)) (.var 7)) (Formula.mem (.pair (.var 15) (.var 14)) (.var 8)))))))))) (Formula.imp (Formula.ex 13 (Formula.ex 14 (Formula.ex 15 (Formula.con (Formula.mem (.pair (.var 12) (.var 13)) (.var 4)) (Formula.con (Formula.mem (.pair (.var 12) (.var 14)) (.var 5)) (Formula.con (Formula.mem (.pair (.var 15) (.var 10)) (.var 6)) (Formula.con (Formula.mem (.pair (.var 15) (.var 13)) (.var 7)) (Formula.mem (.pair (.var 15) (.var 14)) (.var 8))))))))) (Formula.mem (.pair (.var 11) (.var 12)) (.var 9)))))) (Formula.eq (.var 0) (.pair (.var 10) (.var 11))))))))
    (fun i => if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 1 else if i = 4 then 1 else if i = 5 then 1 else if i = 6 then 1 else if i = 7 then 1 else if i = 8 then 1 else if i = 9 then 1 else 0)
    (fun i => if i = 1 then X else if i = 2 then E else if i = 3 then P else if i = 4 then p1 else if i = 5 then p2 else if i = 6 then r else if i = 7 then s else if i = 8 then f else if i = 9 then R else d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

include h in
theorem union_instance (A B : U) :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ (N.mem z A ∨ N.mem z B) := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    (Formula.dis (Formula.mem (.var 0) (.var 1)) (Formula.mem (.var 0) (.var 2)))
    (fun i => if i = 1 then 1 else if i = 2 then 1 else 0)
    (fun i => if i = 1 then A else if i = 2 then B else d) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

end Instances
end Expansion
end NFUTopos
