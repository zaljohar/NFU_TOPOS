import NFUTopos.RankCut
namespace NFUTopos
universe u v

/-- Internal sets below alpha are represented by NFU sets. The ambient
    membership relation in this interface is ordinary M-membership on V_alpha.
    Rank bounds, replacement and powerset fields must ultimately be discharged
    by an actual ZFC model, not postulated at the final endpoint. -/
structure Presentation {U : Type u} {I : Type v} (N : Signature U) (C : RankCut U I) where
  represent : ∀ X : U → Prop, C.internal X ↔
    ∃ a, N.isSet a ∧ ∀ x, N.mem x a ↔ X x
  set_in_domain : ∀ x, N.isSet x → C.domain x
  all_pairs_empty : ∀ x y, Empty N (N.pair x y)
  pair_injective : ∀ a b c d, N.pair a b = N.pair c d → a = c ∧ b = d
  code : U → U
  code_injective : ∀ x y, code x = code y → x = y
  code_empty : ∀ x, Empty N (code x)
  code_closed : ∀ x, C.domain x → C.domain (code x)
  pair_closed : ∀ x y, C.domain x → C.domain y → C.domain (N.pair x y)
  graph_internal : ∀ X : U → Prop, C.internal X →
    C.internal (fun z => ∃ x, X x ∧ z = N.pair x (code x))
  coded_product_internal : ∀ X Y : U → Prop, C.internal X → C.internal Y →
    C.internal (fun z => ∃ x y, X x ∧ Y y ∧ z = N.pair (code x) (code y))
  ambientMem : U → U → Prop
  ambient_ext : ∀ e f, (∀ a, ambientMem a e ↔ ambientMem a f) → e = f
  ambient_represent : ∀ X : U → Prop, C.internal X → C.Bounded X →
    ∃ e, ∀ a, ambientMem a e ↔ X a
  power_internal : ∀ X : U → Prop, C.internal X → C.Bounded X →
    C.internal (fun e => ∀ a, ambientMem a e → X a)
  power_bounded : ∀ X : U → Prop, C.Bounded X →
    C.Bounded (fun e => ∀ a, ambientMem a e → X a)
  incidence_internal : ∀ X Y : U → Prop, C.internal X → C.internal Y →
    C.internal (fun z => ∃ e a, Y e ∧ X a ∧ ambientMem a e ∧ z = N.pair e a)

namespace Presentation
variable {U : Type u} {I : Type v} {N : Signature U} {C : RankCut U I}
variable (P : Presentation N C)

def expansion : Expansion U :=
  { toSignature := N, F := fun x y => C.domain x ∧ y = P.code x }

@[simp] theorem domain_iff (x : U) : P.expansion.domain x ↔ C.domain x := by
  constructor
  · intro h
    obtain ⟨y, hy, _⟩ := h
    exact hy
  · intro h
    exact ⟨P.code x, h, rfl⟩

theorem f1 : P.expansion.F1 := by
  intro a b c d hab hcd
  change C.domain a ∧ b = P.code a at hab
  change C.domain c ∧ d = P.code c at hcd
  constructor
  · intro h
    rw [hab.2, hcd.2, h]
  · intro h
    apply P.code_injective
    exact hab.2.symm.trans (h.trans hcd.2)

theorem f2 : P.expansion.F2 := by
  intro x y h
  change C.domain x ∧ y = P.code x at h
  rw [h.2]
  exact P.code_empty x

theorem f3 : P.expansion.F3 := by
  intro x hx
  exact (P.domain_iff x).2 (P.set_in_domain x hx)

theorem f4 : P.expansion.F4 := by
  intro a b c d hab hcd
  change C.domain a ∧ b = P.code a at hab
  change C.domain c ∧ d = P.code c at hcd
  apply (P.domain_iff _).2
  rw [hab.2, hcd.2]
  exact P.pair_closed _ _ (P.code_closed _ hab.1) (P.code_closed _ hcd.1)

include P in
theorem extension_internal (a : U) (ha : N.isSet a) :
    C.internal (fun x => N.mem x a) :=
  (P.represent _).2 ⟨a, ha, fun _ => Iff.rfl⟩

theorem object_members (a : U) (ha : P.expansion.object a) :
    ∀ x, N.mem x a → C.domain x := by
  intro x hx
  exact (P.domain_iff x).1 (ha.2 x hx)

theorem lf : P.expansion.LF := by
  intro A hA
  have hX := P.extension_internal A hA.1
  obtain ⟨g, hg, hgraph⟩ := (P.represent _).1 (P.graph_internal _ hX)
  refine ⟨g, hg, ?_⟩
  intro z
  constructor
  · intro hz
    obtain ⟨x, hx, heq⟩ := (hgraph z).1 hz
    exact ⟨x, P.code x, hx, ⟨P.object_members A hA x hx, rfl⟩, heq⟩
  · intro hz
    obtain ⟨x, y, hx, hxy, heq⟩ := hz
    change C.domain x ∧ y = P.code x at hxy
    apply (hgraph z).2
    exact ⟨x, hx, heq.trans (congrArg (N.pair x) hxy.2)⟩

theorem products : P.expansion.products := by
  intro A B hA hB
  have hX := P.extension_internal A hA.1
  have hY := P.extension_internal B hB.1
  obtain ⟨g, hg, hgraph⟩ := (P.represent _).1 (P.coded_product_internal _ _ hX hY)
  refine ⟨g, hg, ?_⟩
  intro z
  constructor
  · intro hz
    obtain ⟨a, b, ha, hb, heq⟩ := (hgraph z).1 hz
    exact ⟨a, b, P.code a, P.code b, ha, hb,
      ⟨P.object_members A hA a ha, rfl⟩,
      ⟨P.object_members B hB b hb, rfl⟩, heq⟩
  · intro hz
    obtain ⟨a, b, u, v, ha, hb, hu, hv, heq⟩ := hz
    change C.domain a ∧ u = P.code a at hu
    change C.domain b ∧ v = P.code b at hv
    apply (hgraph z).2
    refine ⟨a, b, ha, hb, ?_⟩
    exact heq.trans ((congrArg (fun w => N.pair w v) hu.2).trans
      (congrArg (N.pair (P.code a)) hv.2))

theorem pr : P.expansion.PR := by
  intro A hA
  let X : U → Prop := fun a => N.mem a A
  let Y : U → Prop := fun e => ∀ a, P.ambientMem a e → X a
  have hX : C.internal X := P.extension_internal A hA.1
  have hXD : ∀ a, X a → C.domain a := P.object_members A hA
  have hXB := C.bounded_of_internal X hX hXD
  have hY : C.internal Y := P.power_internal X hX hXB
  obtain ⟨n, hn⟩ := P.power_bounded X hXB
  have hYD : ∀ e, Y e → C.domain e := fun e he => ⟨n, hn e he⟩
  obtain ⟨E, hE, hEmem⟩ := (P.represent Y).1 hY
  obtain ⟨R, hR, hRmem⟩ := (P.represent _).1 (P.incidence_internal X Y hX hY)
  have hobj : P.expansion.object E := by
    refine ⟨hE, ?_⟩
    intro e he
    exact (P.domain_iff e).2 (hYD e ((hEmem e).1 he))
  have hinc : ∀ e a, N.mem (N.pair e a) R ↔ Y e ∧ X a ∧ P.ambientMem a e := by
    intro e a
    constructor
    · intro h
      obtain ⟨e', a', he, ha, hm, hp⟩ := (hRmem _).1 h
      obtain ⟨heq, haq⟩ := P.pair_injective e a e' a' hp
      subst e'
      subst a'
      exact ⟨he, ha, hm⟩
    · intro h
      exact (hRmem _).2 ⟨e, a, h.1, h.2.1, h.2.2, rfl⟩
  refine ⟨E, R, hobj, hR, ?_, ?_⟩
  · intro z hz
    obtain ⟨e, a, he, ha, _, hp⟩ := (hRmem z).1 hz
    exact ⟨e, a, (hEmem e).2 he, ha, hp⟩
  · intro S hS
    have hSint := P.extension_internal S hS.1
    have hSD : ∀ a, N.mem a S → C.domain a := fun a ha => hXD a (hS.2 a ha)
    have hSB := C.bounded_of_internal _ hSint hSD
    obtain ⟨e, he⟩ := P.ambient_represent _ hSint hSB
    have heY : Y e := fun a ha => hS.2 a ((he a).1 ha)
    refine ⟨e, (hEmem e).2 heY, ?_, ?_⟩
    · intro a ha
      constructor
      · intro h
        exact (hinc e a).2 ⟨heY, ha, (he a).2 h⟩
      · intro h
        exact (he a).1 ((hinc e a).1 h).2.2
    · intro e' he' hr
      have he'Y : Y e' := (hEmem e').1 he'
      apply P.ambient_ext
      intro a
      constructor
      · intro h
        have ha := he'Y a h
        have hR' := (hinc e' a).2 ⟨he'Y, ha, h⟩
        exact (he a).2 ((hr a ha).2 hR')
      · intro h
        have ha := heY a h
        have hS' := (he a).1 h
        exact ((hinc e' a).1 ((hr a ha).1 hS')).2.2

theorem extension_axioms (hN : NFUAxioms N) : P.expansion.Axioms :=
  ⟨hN, P.f1, P.f2, P.f3, P.f4, P.lf, P.pr⟩

theorem domain_not_a_set
    (hstrict : ∀ n : Nat, ∃ x, C.domain x ∧ ¬ C.stage (C.std n) x) :
    ¬ ∃ a, N.isSet a ∧ ∀ x, N.mem x a ↔ P.expansion.domain x := by
  intro h
  obtain ⟨a, ha, hmem⟩ := h
  apply C.domain_not_internal hstrict
  apply (P.represent _).2
  exact ⟨a, ha, fun x => (hmem x).trans (P.domain_iff x)⟩

theorem all_sets_object (h : P.expansion.F3) (A : U)
    (hA : P.expansion.setOfSets A) : P.expansion.object A :=
  ⟨hA.1, fun x hx => h x (hA.2 x hx)⟩

end Presentation
end NFUTopos
