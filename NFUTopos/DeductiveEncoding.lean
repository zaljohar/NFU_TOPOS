import NFUTopos.Tableau
import NFUTopos.ZFCEncoding

namespace NFUTopos.Deductive
universe u
open P

/- Embed the actual frozen pure membership syntax. -/
@[simp] theorem eval_fromZF {U : Type u} (I : Interpretation U) (v c : Nat → U)
    (p : ZFFormula) : (fromZF p).eval I v c ↔ p.eval I.mem v := by
  induction p generalizing v with
  | eq i j => rfl
  | mem i j => rfl
  | bot => rfl
  | imp p q hp hq => simp [fromZF,P.eval,ZFFormula.eval,hp,hq]
  | all i p hp => simp [fromZF,P.eval,ZFFormula.eval,hp]

@[simp] theorem fromZF_pb (p : ZFFormula) : (fromZF p).pb = 0 := by
  induction p <;> simp_all [fromZF,P.pb,T.pb]
/- ZFC axioms are precisely the universal closures of the previously proved
    ZFCode encoding. No F-symbol or pairing symbol occurs. -/
theorem zfcTheory_pb {s : P} (h : ZFCTheory s) : s.pb = 0 := by
  obtain ⟨p,hp,rfl⟩ := h
  have aux (is : List Nat) : (P.allMany is (fromZF p)).pb = 0 := by
    induction is <;> simp_all [P.allMany,P.pb]
  exact aux _

theorem zfcTheory_iff {U : Type u} (I : Interpretation U) (v c : Nat → U)
    (hn : Nonempty U) : (∀ s, ZFCTheory s → s.eval I v c) ↔ ZFCAxioms I.mem := by
  constructor
  · intro h
    apply ZFCode.axioms_of_models hn
    intro p hp w
    exact (eval_fromZF I w c p).mp ((P.eval_close I c v _).mp (h _ ⟨p,hp,rfl⟩) w)
  · intro h s hs
    obtain ⟨p,hp,rfl⟩ := hs
    apply (P.eval_close I c v _).mpr
    intro w
    exact (eval_fromZF I w c p).mpr (ZFCode.models_of_axioms h p hp w)

/- Encode the ordinary NFU fragment, with capture-free uniform renaming. -/
@[simp] theorem eval_fromTerm {U : Type u} (N : Expansion U) (v c : Nat → U)
    (f : Nat → Nat) (t : Term) :
    (fromTerm f t).eval (Interpretation.ofExpansion N) v c = t.eval N.toSignature (v ∘ f) := by
  induction t <;> simp_all [fromTerm,T.eval,Term.eval,Interpretation.ofExpansion,Function.comp_def]

@[simp] theorem eval_fromNF {U : Type u} (N : Expansion U) (v c : Nat → U)
    (f : Nat → Nat) (hf : Function.Injective f) (p : Formula) :
    (fromNF f p).eval (Interpretation.ofExpansion N) v c ↔ p.eval N.toSignature (v ∘ f) := by
  induction p generalizing v with
  | eq a b => simp [fromNF,P.eval,Formula.eval]
  | mem a b =>
    change N.mem ((fromTerm f a).eval (Interpretation.ofExpansion N) v c)
      ((fromTerm f b).eval (Interpretation.ofExpansion N) v c) ↔ _
    rw [eval_fromTerm, eval_fromTerm]
    rfl
  | isSet a =>
    change N.isSet ((fromTerm f a).eval (Interpretation.ofExpansion N) v c) ↔ _
    rw [eval_fromTerm]
    rfl
  | bot => rfl
  | imp p q hp hq => simp [fromNF,P.eval,Formula.eval,hp,hq]
  | all i p hp =>
    have he (x : U) : update v (f i) x ∘ f = update (v ∘ f) i x := by
      funext j; by_cases h : j=i
      · subst j; simp [update]
      · have h' : f j ≠ f i := fun e => h (hf e)
        simp [Function.comp_def,update,h,h']
    simp only [fromNF,P.eval,Formula.eval,hp,he]

namespace TargetCode

-- Small constructors used only for the explicit object-language templates.
/- Exact PR including the graph-support conjunct from Specification.lean.
    A=0, E=1, R=2, S=3, e=4, e'=5, a=6, graph member z=7. -/
/- Fresh low names are 0 (the comprehension witness) and 1 (test member).
    All original names, including binders, are moved above them. -/
-- A finite stratification certificate. No unbounded type assignment is
-- part of a tableau proof or of the syntactic axiom certificate.
theorem level_agree (t s : Nat → Int) (a : Term)
    (h : ∀ i, i < termBound a → t i = s i) : a.level t = a.level s := by
  induction a with
  | var i => exact h i (by simp [termBound])
  | pair a b ha hb => exact ha (fun i hi => h i (by simp only [termBound]; omega))

theorem typed_agree (t s : Nat → Int) (a : Term)
    (h : ∀ i, i < termBound a → t i = s i) : a.wellTyped t ↔ a.wellTyped s := by
  induction a with
  | var i => rfl
  | pair a b ha hb =>
    have h₁ : ∀ i, i < termBound a → t i = s i := fun i hi => h i (by simp only [termBound]; omega)
    have h₂ : ∀ i, i < termBound b → t i = s i := fun i hi => h i (by simp only [termBound]; omega)
    simp only [Term.wellTyped,ha h₁,hb h₂,level_agree t s a h₁,level_agree t s b h₂]

theorem strat_agree (t s : Nat → Int) (p : Formula)
    (h : ∀ i, i < formulaBound p → t i = s i) : p.stratified t ↔ p.stratified s := by
  induction p with
  | eq a b =>
    have h₁ : ∀ i, i < termBound a → t i = s i := fun i hi => h i (by simp only [formulaBound]; omega)
    have h₂ : ∀ i, i < termBound b → t i = s i := fun i hi => h i (by simp only [formulaBound]; omega)
    simp only [Formula.stratified,typed_agree t s a h₁,typed_agree t s b h₂,
      level_agree t s a h₁,level_agree t s b h₂]
  | mem a b =>
    have h₁ : ∀ i, i < termBound a → t i = s i := fun i hi => h i (by simp only [formulaBound]; omega)
    have h₂ : ∀ i, i < termBound b → t i = s i := fun i hi => h i (by simp only [formulaBound]; omega)
    simp only [Formula.stratified,typed_agree t s a h₁,typed_agree t s b h₂,
      level_agree t s a h₁,level_agree t s b h₂]
  | isSet a => exact typed_agree t s a h
  | bot => rfl
  | imp a b ha hb =>
    simp only [Formula.stratified,ha (fun i hi => h i (by simp only [formulaBound]; omega)),
      hb (fun i hi => h i (by simp only [formulaBound]; omega))]
  | all i p hp => exact hp (fun j hj => h j (by simp only [formulaBound]; omega))

theorem finite_certificate (p : Formula) (t : Nat → Int) (ht : p.stratified t) :
    ∃ l : List Int, p.stratified (finiteTy l) := by
  let l := (List.range (formulaBound p)).map t
  refine ⟨l,(strat_agree t (finiteTy l) p ?_).mp ht⟩
  intro i hi
  simp [finiteTy,l,List.getElem?_map,List.getElem?_range,hi]

-- The following local simp rules evaluate only formula constructors, not
-- the arbitrary stratified formula inside a comprehension instance.
@[simp] theorem eval_e {U : Type u} (I : Interpretation U) (v c : Nat → U) (a b : Nat) :
    (e a b).eval I v c ↔ v a = v b := Iff.rfl
@[simp] theorem eval_m {U : Type u} (I : Interpretation U) (v c : Nat → U) (a b : Nat) :
    (m a b).eval I v c ↔ I.mem (v a) (v b) := Iff.rfl
@[simp] theorem eval_s {U : Type u} (I : Interpretation U) (v c : Nat → U) (a : Nat) :
    (s a).eval I v c ↔ I.isSet (v a) := Iff.rfl
@[simp] theorem eval_f {U : Type u} (I : Interpretation U) (v c : Nat → U) (a b : Nat) :
    (f a b).eval I v c ↔ I.code (v a) (v b) := Iff.rfl
@[simp] theorem eval_all {U : Type u} (I : Interpretation U) (v c : Nat → U) (i : Nat) (p : P) :
    (P.all i p).eval I v c ↔ ∀ x, p.eval I (update v i x) c := Iff.rfl
@[simp] theorem eval_imp {U : Type u} (I : Interpretation U) (v c : Nat → U) (p q : P) :
    (P.imp p q).eval I v c ↔ (p.eval I v c → q.eval I v c) := Iff.rfl

@[simp] theorem eval_instanceAt {U : Type u} (N : Expansion U) (v c : Nat → U)
    (p : Formula) (i : Nat) :
    (instanceAt p i).eval (Interpretation.ofExpansion N) v c ↔
      p.eval N.toSignature (update (ZFCode.params v) i (v 1)) := by
  have he (x : U) : update v (ZFCode.high i) x ∘ ZFCode.high =
      update (ZFCode.params v) i x := ZFCode.params_high_update v i x
  have hn : 1 ≠ ZFCode.high i := by simp [ZFCode.high]
  simp only [instanceAt,eval_all,eval_imp,eval_e,eval_fromNF _ _ _ _ ZFCode.high_inj,he,
    ZFCode.update_at,ZFCode.update_off _ _ _ _ hn]
  exact ⟨fun h => h (v 1) rfl, fun h x hx => hx.symm ▸ h⟩

/- Every frozen NFU+F axiom gives its syntactic counterpart, including all
    stratified comprehension instances. -/
theorem models_of_axioms {U : Type u} {N : Expansion U} (h : N.Axioms)
    (p : P) (hp : IsAxiom p) (v c : Nat → U) : p.eval (Interpretation.ofExpansion N) v c := by
  classical
  cases hp with
  | sethood => simpa [sethood,allMany,Interpretation.ofExpansion,update] using h.base.sethood
  | ext => simpa [extensionality,allMany,Interpretation.ofExpansion,update] using h.base.extensionality
  | pair => simpa [pairInjective,allMany,P.eval,T.eval,Interpretation.ofExpansion,update] using h.base.pair_injective
  | emptyPair => simpa [emptyPair,em,allMany,Empty,P.eval,T.eval,Interpretation.ofExpansion,update] using h.base.empty_pair
  | f1 => simpa [TargetCode.f1,allMany,Expansion.F1,Interpretation.ofExpansion,update] using h.f1
  | f2 => simpa [TargetCode.f2,em,allMany,Expansion.F2,Empty,Interpretation.ofExpansion,update] using h.f2
  | f3 => simpa [TargetCode.f3,dom,Expansion.F3,Expansion.domain,Interpretation.ofExpansion,update] using h.f3
  | f4 => simpa [TargetCode.f4,allMany,Expansion.F4,Expansion.domain,P.eval,T.eval,Interpretation.ofExpansion,update] using h.f4
  | lf => simpa [TargetCode.lf,obj,dom,pe,exMany,Expansion.LF,Expansion.object,Expansion.domain,
      P.eval,T.eval,Interpretation.ofExpansion,update] using h.lf
  | pr => simpa [TargetCode.pr,prSupport,prUnique,obj,dom,pe,pm,sub,rep,exMany,Expansion.PR,Expansion.object,
      Expansion.domain,Expansion.represents,Subset,P.eval,T.eval,Interpretation.ofExpansion,update] using h.pr
  | comp p i l ht =>
    simp [comprehension,ZFCode.update_at,ZFCode.update_off,ZFCode.params_low_update]
    exact h.base.comprehension p (finiteTy l) (ZFCode.params v) i ht

/- The converse is needed for a faithful, not merely sound, encoding. -/
theorem axioms_of_models {U : Type u} {N : Expansion U} (hn : Nonempty U)
    (c : Nat → U)
    (h : ∀ p, IsAxiom p → ∀ v : Nat → U, p.eval (Interpretation.ofExpansion N) v c) : N.Axioms := by
  classical
  let v : Nat → U := fun _ => Classical.choice hn
  refine ⟨⟨hn,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · simpa [sethood,allMany,Interpretation.ofExpansion,update] using h _ .sethood v
  · simpa [extensionality,allMany,Interpretation.ofExpansion,update] using h _ .ext v
  · simpa [pairInjective,allMany,P.eval,T.eval,Interpretation.ofExpansion,update] using h _ .pair v
  · intro p t w i ht
    obtain ⟨l,hl⟩ := finite_certificate p t ht
    have hh := h _ (.comp p i l hl) (ZFCode.extend w)
    simp [comprehension,ZFCode.update_at,ZFCode.update_off,ZFCode.params_low_update] at hh
    exact hh
  · simpa [emptyPair,em,allMany,Empty,P.eval,T.eval,Interpretation.ofExpansion,update] using h _ .emptyPair v
  · simpa [TargetCode.f1,allMany,Expansion.F1,Interpretation.ofExpansion,update] using h _ .f1 v
  · simpa [TargetCode.f2,em,allMany,Expansion.F2,Empty,Interpretation.ofExpansion,update] using h _ .f2 v
  · simpa [TargetCode.f3,dom,Expansion.F3,Expansion.domain,Interpretation.ofExpansion,update] using h _ .f3 v
  · simpa [TargetCode.f4,allMany,Expansion.F4,Expansion.domain,P.eval,T.eval,Interpretation.ofExpansion,update] using h _ .f4 v
  · simpa [TargetCode.lf,obj,dom,pe,exMany,Expansion.LF,Expansion.object,Expansion.domain,
      P.eval,T.eval,Interpretation.ofExpansion,update] using h _ .lf v
  · simpa [TargetCode.pr,prSupport,prUnique,obj,dom,pe,pm,sub,rep,exMany,Expansion.PR,
      Expansion.object,Expansion.domain,Expansion.represents,Subset,P.eval,T.eval,
      Interpretation.ofExpansion,update] using h _ .pr v


end TargetCode

theorem conTarget_of_axioms {U : Type u} {N : Expansion U} (h : N.Axioms) : ConTarget := by
  classical
  let v : Nat → U := fun _ => Classical.choice h.base.nonempty
  apply consistent_of_model (Interpretation.ofExpansion N) v v
  intro s hs
  obtain ⟨b,p⟩ := s
  obtain ⟨hb,q,hq,he⟩ := hs
  change b = true at hb
  change p = q.close at he
  subst b; subst p
  exact (P.eval_close _ _ _ _).mpr (fun w => TargetCode.models_of_axioms h q hq w v)

/-- Parameter-freeness of the ordinary NFU syntax. -/
@[simp] theorem fromTerm_pb (f : Nat → Nat) (a : Term) : (fromTerm f a).pb = 0 := by
  induction a <;> simp_all [fromTerm,T.pb]
@[simp] theorem fromNF_pb (f : Nat → Nat) (p : Formula) : (fromNF f p).pb = 0 := by
  induction p <;> simp_all [fromNF,P.pb]

theorem TargetCode.axiom_pb {p : P} (h : TargetCode.IsAxiom p) : p.pb = 0 := by
  cases h <;> simp [TargetCode.sethood,TargetCode.extensionality,TargetCode.pairInjective,
    TargetCode.emptyPair,TargetCode.f1,TargetCode.f2,TargetCode.f3,TargetCode.f4,
    TargetCode.lf,TargetCode.pr,TargetCode.prSupport,TargetCode.prUnique,
    TargetCode.comprehension,TargetCode.instanceAt,TargetCode.e,TargetCode.m,TargetCode.s,
    TargetCode.f,TargetCode.pe,TargetCode.pm,TargetCode.em,TargetCode.dom,TargetCode.obj,
    TargetCode.sub,TargetCode.rep,P.allMany,P.exMany,P.ex,P.iff,P.conj,P.neg,P.pb,T.pb]

theorem targetTheory_pb {s : P} (h : TargetTheory s) : s.pb = 0 := by
  obtain ⟨p,hp,rfl⟩ := h
  have aux (is : List Nat) : (P.allMany is p).pb = 0 := by
    induction is <;> simp_all [P.allMany,P.pb,TargetCode.axiom_pb hp]
  exact aux _

theorem targetTheory_iff {U : Type u} (N : Expansion U) (v c : Nat → U) (hn : Nonempty U) :
    (∀ p, TargetTheory p → p.eval (Interpretation.ofExpansion N) v c) ↔ N.Axioms := by
  constructor
  · intro h
    apply TargetCode.axioms_of_models hn c
    intro p hp w
    exact (P.eval_close _ c v p).mp (h _ ⟨p,hp,rfl⟩) w
  · intro h p hp
    obtain ⟨q,hq,rfl⟩ := hp
    exact (P.eval_close _ c v q).mpr (fun w => TargetCode.models_of_axioms h q hq w c)

theorem conZFC_of_model (h : HasZFCModel) : ConZFC := by
  obtain ⟨U,m,hm⟩ := h
  let I := Interpretation.ofZF m
  let v : Nat → U := fun _ => Classical.choice hm.nonempty
  have hs := (zfcTheory_iff I v v hm.nonempty).mpr hm
  apply consistent_of_model I v v
  intro s hh
  obtain ⟨b,p⟩ := s
  obtain ⟨hb,hp⟩ := hh
  change b = true at hb
  subst b
  exact hs p hp


end NFUTopos.Deductive
