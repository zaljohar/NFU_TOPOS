import NFUTopos.HenkinGround

namespace NFUTopos.Deductive

/-- The exact saturation properties obtained by the previous finite construction. -/
structure Henkin (H : Signed → Prop) : Prop where
  consistent : Consistent H
  decides : ∀ p, H (true,p) ∨ H (false,p)
  witness : ∀ i p, H (false,P.all i p) → ∃ k, H (false,p.inst i k)
  names : ∀ t, ∃ k, H (true,P.eq (.par k) t)

theorem saturation_henkin {G : Signed → Prop} (hG : ∀ s, G s → s.2.pb = 0)
    (h : Consistent G) : Henkin (Saturated G) :=
  ⟨saturated_consistent hG h,saturation_decides G,
    fun _ _ => saturation_witness hG h,saturation_names G⟩

theorem Equates.mono {l r : Context} {a b : T} (h : Equates l a b)
    (hr : ∀ s ∈ l, s ∈ r) : Equates r a b := by
  induction h with
  | hyp hm => exact .hyp (hr _ hm)
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂

namespace Henkin
variable {H : Signed → Prop} (h : Henkin H)

def Pos (H : Signed → Prop) (p : P) : Prop := H (true,p)

include h in
theorem neg_iff {p : P} : H (false,p) ↔ ¬ Pos H p := by
  constructor
  · intro hf hp; exact no_both h.consistent ⟨hp,hf⟩
  · intro hn; exact (h.decides p).resolve_left hn

include h in
theorem pos_of_refute_neg (p : P) (l : Context) (hl : ∀ s ∈ l, H s)
    (hr : Refute ((false,p)::l)) : Pos H p := by
  classical
  by_contra hn
  apply h.consistent ((false,p)::l) _ hr
  intro s hs
  rcases List.mem_cons.mp hs with hs|hs
  · subst s; exact h.neg_iff.mpr hn
  · exact hl s hs

include h in
theorem posEqOf {l : Context} {a b : T} (hl : ∀ s ∈ l, H s)
    (he : Equates l a b) : Pos H (P.eq a b) := by
  apply h.pos_of_refute_neg _ l hl
  apply Refute.eqFalse (he.mono (fun s hs => List.mem_cons.mpr (Or.inr hs)))
  simp

include h in
theorem eq_refl (a : T) : Pos H (P.eq a a) :=
  h.posEqOf (l:=[]) (by simp) (.refl a)
include h in
theorem eq_symm {a b : T} (he : Pos H (P.eq a b)) : Pos H (P.eq b a) := by
  apply h.posEqOf (l:=[(true,P.eq a b)])
  · intro s hs; simpa using (List.mem_singleton.mp hs).symm ▸ he
  · exact .symm (.hyp (by simp))
include h in
theorem eq_trans {a b c : T} (he : Pos H (P.eq a b)) (hf : Pos H (P.eq b c)) :
    Pos H (P.eq a c) := by
  apply h.posEqOf (l:=[(true,P.eq a b),(true,P.eq b c)])
  · intro s hs; simp at hs; rcases hs with hs|hs <;> subst s <;> assumption
  · exact .trans (b := b) (.hyp (by simp)) (.hyp (by simp))
include h in
theorem eq_pair {a b c d : T} (he : Pos H (P.eq a c)) (hf : Pos H (P.eq b d)) :
    Pos H (P.eq (.pair a b) (.pair c d)) := by
  apply h.posEqOf (l:=[(true,P.eq a c),(true,P.eq b d)])
  · intro s hs; simp at hs; rcases hs with hs|hs <;> subst s <;> assumption
  · exact .pair (.hyp (by simp)) (.hyp (by simp))

include h in
theorem eq_congr {a b c d : T} (he : Pos H (P.eq a c)) (hf : Pos H (P.eq b d)) :
    Pos H (P.eq a b) ↔ Pos H (P.eq c d) :=
  ⟨fun hab => h.eq_trans (h.eq_trans (h.eq_symm he) hab) hf,
    fun hcd => h.eq_trans (h.eq_trans he hcd) (h.eq_symm hf)⟩

include h in
theorem mem_move {a b c d : T} (he : Pos H (P.eq a c)) (hf : Pos H (P.eq b d))
    (hm : Pos H (P.mem a b)) : Pos H (P.mem c d) := by
  apply h.pos_of_refute_neg _ [(true,P.eq a c),(true,P.eq b d),(true,P.mem a b)]
  · intro s hs; simp at hs; rcases hs with hs|hs|hs <;> subst s <;> assumption
  · exact Refute.memClash (a := a) (b := b) (c := c) (d := d) (.hyp (by simp)) (.hyp (by simp)) (by simp) (by simp)
include h in
theorem mem_congr {a b c d : T} (he : Pos H (P.eq a c)) (hf : Pos H (P.eq b d)) :
    Pos H (P.mem a b) ↔ Pos H (P.mem c d) :=
  ⟨h.mem_move he hf,h.mem_move (h.eq_symm he) (h.eq_symm hf)⟩

include h in
theorem set_move {a b : T} (he : Pos H (P.eq a b)) (hs : Pos H (P.isSet a)) :
    Pos H (P.isSet b) := by
  apply h.pos_of_refute_neg _ [(true,P.eq a b),(true,P.isSet a)]
  · intro s hm; simp at hm; rcases hm with hm|hm <;> subst s <;> assumption
  · exact Refute.setClash (a := a) (b := b) (.hyp (by simp)) (by simp) (by simp)
include h in
theorem set_congr {a b : T} (he : Pos H (P.eq a b)) :
    Pos H (P.isSet a) ↔ Pos H (P.isSet b) :=
  ⟨h.set_move he,h.set_move (h.eq_symm he)⟩

include h in
theorem code_move {a b c d : T} (he : Pos H (P.eq a c)) (hf : Pos H (P.eq b d))
    (hm : Pos H (P.code a b)) : Pos H (P.code c d) := by
  apply h.pos_of_refute_neg _ [(true,P.eq a c),(true,P.eq b d),(true,P.code a b)]
  · intro s hs; simp at hs; rcases hs with hs|hs|hs <;> subst s <;> assumption
  · exact Refute.codeClash (a := a) (b := b) (c := c) (d := d) (.hyp (by simp)) (.hyp (by simp)) (by simp) (by simp)
include h in
theorem code_congr {a b c d : T} (he : Pos H (P.eq a c)) (hf : Pos H (P.eq b d)) :
    Pos H (P.code a b) ↔ Pos H (P.code c d) :=
  ⟨h.code_move he hf,h.code_move (h.eq_symm he) (h.eq_symm hf)⟩

include h in
theorem not_bot : ¬ Pos H P.bot := by
  intro hp
  exact h.consistent [(true,P.bot)] (by intro s hs; simpa using (List.mem_singleton.mp hs).symm ▸ hp)
    (Refute.bot (by simp))

include h in
theorem pos_imp (p q : P) : Pos H (P.imp p q) ↔ (Pos H p → Pos H q) := by
  classical
  constructor
  · intro hi hp
    apply h.pos_of_refute_neg _ [(true,P.imp p q),(true,p)]
    · intro s hs; simp at hs; rcases hs with hs|hs <;> subst s <;> assumption
    · apply Refute.impTrue (p:=p) (q:=q) (by simp)
      · exact Refute.clash (p := p) (by simp) (by simp)
      · exact Refute.clash (p := q) (by simp) (by simp)
  · intro hi
    by_contra hn
    have hf := h.neg_iff.mpr hn
    by_cases hp : Pos H p
    · have hq := hi hp
      apply h.consistent [(false,P.imp p q),(true,q)]
        (by intro s hs; simp at hs; rcases hs with hs|hs <;> subst s <;> assumption)
      apply Refute.impFalse (p:=p) (q:=q) (by simp)
      exact Refute.clash (p := q) (by simp) (by simp)
    · have hp' := h.neg_iff.mpr hp
      apply h.consistent [(false,P.imp p q),(false,p)]
        (by intro s hs; simp at hs; rcases hs with hs|hs <;> subst s <;> assumption)
      apply Refute.impFalse (p:=p) (q:=q) (by simp)
      exact Refute.clash (p := p) (by simp) (by simp)

include h in
theorem pos_all (i : Nat) (p : P) : Pos H (P.all i p) ↔ ∀ k, Pos H (p.inst i k) := by
  classical
  constructor
  · intro ha k
    apply h.pos_of_refute_neg _ [(true,P.all i p)]
    · intro s hs; simpa using (List.mem_singleton.mp hs).symm ▸ ha
    · apply Refute.allTrue (i := i) (p := p) k (by simp)
      exact Refute.clash (p := p.inst i k) (by simp) (by simp)
  · intro ha
    by_contra hn
    obtain ⟨k,hk⟩ := h.witness i p (h.neg_iff.mpr hn)
    exact (h.neg_iff.mp hk) (ha k)

noncomputable def termName (t : T) : Nat := Classical.choose (h.names t)
theorem name_eq (t : T) : Pos H (P.eq (.par (h.termName t)) t) :=
  Classical.choose_spec (h.names t)

-- The Henkin domain is a quotient of the auxiliary parameter names.
def nameSetoid : Setoid Nat where
  r i j := Pos H (P.eq (.par i) (.par j))
  iseqv := ⟨fun i => h.eq_refl _,fun he => h.eq_symm he,fun he hf => h.eq_trans he hf⟩

abbrev Dom := Quotient h.nameSetoid

def cls (i : Nat) : h.Dom := Quotient.mk h.nameSetoid i

theorem cls_eq {i j : Nat} : h.cls i = h.cls j ↔ Pos H (P.eq (.par i) (.par j)) :=
  ⟨Quotient.exact,@Quotient.sound _ h.nameSetoid i j⟩

instance : Nonempty h.Dom := ⟨h.cls 0⟩

theorem pairName_congr {i j k l : Nat}
    (hi : Pos H (P.eq (.par i) (.par k))) (hj : Pos H (P.eq (.par j) (.par l))) :
    h.cls (h.termName (.pair (.par i) (.par j))) = h.cls (h.termName (.pair (.par k) (.par l))) := by
  apply h.cls_eq.mpr
  exact h.eq_trans (h.eq_trans (h.name_eq _) (h.eq_pair hi hj)) (h.eq_symm (h.name_eq _))

noncomputable def pairOp (x y : h.Dom) : h.Dom :=
  Quotient.liftOn₂ x y (fun i j => h.cls (h.termName (.pair (.par i) (.par j))))
    (fun _ _ _ _ hi hj => h.pairName_congr hi hj)

def memOp (x y : h.Dom) : Prop :=
  Quotient.liftOn₂ x y (fun i j => Pos H (P.mem (.par i) (.par j)))
    (fun _ _ _ _ hi hj => propext (h.mem_congr hi hj))

def setOp (x : h.Dom) : Prop :=
  Quotient.liftOn x (fun i => Pos H (P.isSet (.par i)))
    (fun _ _ hi => propext (h.set_congr hi))

def codeOp (x y : h.Dom) : Prop :=
  Quotient.liftOn₂ x y (fun i j => Pos H (P.code (.par i) (.par j)))
    (fun _ _ _ _ hi hj => propext (h.code_congr hi hj))

noncomputable def interpretation : Interpretation h.Dom :=
  ⟨h.memOp,h.setOp,h.pairOp,h.codeOp⟩

@[simp] theorem pair_cls (i j : Nat) : h.interpretation.pair (h.cls i) (h.cls j) =
    h.cls (h.termName (.pair (.par i) (.par j))) := rfl
@[simp] theorem mem_cls (i j : Nat) : h.interpretation.mem (h.cls i) (h.cls j) ↔
    Pos H (P.mem (.par i) (.par j)) := Iff.rfl
@[simp] theorem set_cls (i : Nat) : h.interpretation.isSet (h.cls i) ↔
    Pos H (P.isSet (.par i)) := Iff.rfl
@[simp] theorem code_cls (i j : Nat) : h.interpretation.code (h.cls i) (h.cls j) ↔
    Pos H (P.code (.par i) (.par j)) := Iff.rfl

theorem term_value (v : Nat → Nat) (t : T) :
    t.eval h.interpretation (h.cls ∘ v) h.cls = h.cls (h.termName (t.ground (some ∘ v))) := by
  induction t with
  | var i =>
    change h.cls (v i) = h.cls (h.termName (.par (v i)))
    exact h.cls_eq.mpr (h.eq_symm (h.name_eq _))
  | par i =>
    change h.cls i = h.cls (h.termName (.par i))
    exact h.cls_eq.mpr (h.eq_symm (h.name_eq _))
  | pair a b ha hb =>
    simp only [T.eval,T.ground,ha,hb,pair_cls]
    apply h.cls_eq.mpr
    exact h.eq_trans (h.eq_trans (h.name_eq _) (h.eq_pair (h.name_eq _) (h.name_eq _)))
      (h.eq_symm (h.name_eq _))

/-- Truth lemma for arbitrary named formulas and assignments of parameter names.
    Grounding and its instantiation lemma handle even reused binder names. -/
theorem truth (v : Nat → Nat) (p : P) :
    p.eval h.interpretation (h.cls ∘ v) h.cls ↔ Pos H (p.ground (some ∘ v)) := by
  induction p generalizing v with
  | eq a b =>
    simp only [P.eval,P.ground,h.term_value,h.cls_eq]
    exact h.eq_congr (h.name_eq _) (h.name_eq _)
  | mem a b =>
    simp only [P.eval,P.ground,h.term_value,h.mem_cls]
    exact h.mem_congr (h.name_eq _) (h.name_eq _)
  | isSet a =>
    simp only [P.eval,P.ground,h.term_value,h.set_cls]
    exact h.set_congr (h.name_eq _)
  | code a b =>
    simp only [P.eval,P.ground,h.term_value,h.code_cls]
    exact h.code_congr (h.name_eq _) (h.name_eq _)
  | bot => exact ⟨False.elim,h.not_bot⟩
  | imp a b ha hb => simp only [P.eval,P.ground,ha,hb,h.pos_imp]
  | all i p hp =>
    simp only [P.eval,P.ground,h.pos_all,P.ground_inst]
    have hv (k : Nat) : h.cls ∘ update v i k = update (h.cls ∘ v) i (h.cls k) := by
      funext j; by_cases he : j=i <;> simp [Function.comp_def,update,he]
    have hw (k : Nat) : some ∘ update v i k = update (some ∘ v) i (some k) := by
      funext j; by_cases he : j=i <;> simp [Function.comp_def,update,he]
    constructor
    · intro ha k
      rw [← hw k,← hp (update v i k),hv k]
      exact ha (h.cls k)
    · intro ha x
      induction x using Quotient.inductionOn with
      | _ k =>
        change p.eval h.interpretation (update (h.cls ∘ v) i (h.cls k)) h.cls
        rw [← hv k,hp,hw k]
        exact ha k

end Henkin

/-- Completeness for every parameter-free theory of universally closed formulas.
    The model is small (a quotient of Nat), so the result matches HasZFCModel's
    universe level exactly. -/
theorem model_of_con (Th : P → Prop)
    (hparam : ∀ p, Th p → p.pb = 0)
    (hclosed : ∀ p, Th p → ∀ w, p.ground w = p)
    (hc : Con Th) : ∃ U : Type, Nonempty U ∧ ∃ I : Interpretation U,
      ∃ v c : Nat → U, ∀ p, Th p → p.eval I v c := by
  let G := PositiveTheory Th
  have hG : ∀ s, G s → s.2.pb = 0 := fun s hs => hparam s.2 hs.2
  let h := saturation_henkin hG hc
  let v : Nat → Nat := fun _ => 0
  refine ⟨h.Dom,inferInstance,h.interpretation,h.cls ∘ v,h.cls,?_⟩
  intro p hp
  apply (h.truth v p).mpr
  rw [hclosed p hp]
  exact Or.inl ⟨rfl,hp⟩

/-- The missing source consistency bridge, from an explicit finite proof
    predicate to the exact frozen semantic ZFC axioms. -/
theorem hasZFCModel_of_con (hc : ConZFC) : HasZFCModel := by
  obtain ⟨U,hn,I,v,c,h⟩ := model_of_con ZFCTheory
    (fun _ hp => zfcTheory_pb hp)
    (fun p hp w => by obtain ⟨q,hq,rfl⟩ := hp; exact P.ground_close w _) hc
  exact ⟨U,I.mem,(zfcTheory_iff I v c hn).mp h⟩

/-- Both directions of the syntactic/semantic bridge for the exact source. -/
theorem conZFC_iff_hasModel : ConZFC ↔ HasZFCModel :=
  ⟨hasZFCModel_of_con,conZFC_of_model⟩

/-- The same calculus is complete for the full expanded target language, not
    just for pure membership formulas. -/
theorem target_axioms_model_of_con (hc : ConTarget) :
    ∃ U : Type, ∃ N : Expansion U, N.Axioms := by
  obtain ⟨U,hn,I,v,c,h⟩ := model_of_con TargetTheory
    (fun _ hp => targetTheory_pb hp)
    (fun p hp w => by obtain ⟨q,hq,rfl⟩ := hp; exact P.ground_close w _) hc
  let N : Expansion U := { toSignature := ⟨I.mem,I.isSet,I.pair⟩, F := I.code }
  exact ⟨U,N,(targetTheory_iff N v c hn).mp h⟩

theorem conTarget_iff_hasAxiomsModel : ConTarget ↔ (∃ U : Type, ∃ N : Expansion U, N.Axioms) := by
  constructor
  · exact target_axioms_model_of_con
  · rintro ⟨U,N,h⟩; exact conTarget_of_axioms h


end NFUTopos.Deductive
