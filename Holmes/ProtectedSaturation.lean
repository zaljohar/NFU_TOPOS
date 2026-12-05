import Holmes.ProtectedHenkin

/-! The actual saturation certificate is derived from a consistent protected
stage. The decision and counterexample laws use the fair schedule; the
remaining laws are syntactic theorems of the protected proof system. -/
namespace Holmes.Syntactic.Protected
open Holmes.ModelTheory.ZCSourceSyntax.Relational
open Holmes.Syntactic.Henkin (variableName constantName instanceOf ground)

variable {T : F → Prop}

private theorem constant_ne_zero (n : Nat) : constantName n ≠ 0 := by
  unfold constantName; omega

private theorem zero_ne_constant (n : Nat) : 0 ≠ constantName n := Ne.symm (constant_ne_zero n)

/-- A spare even variable avoids the mistake of substituting BOTH entries
of a reflexive equality when deriving symmetry. -/
theorem eq_symm {n m : Nat}
    (h : Proof OddName T (.eq (constantName n) (constantName m))) :
    Proof OddName T (.eq (constantName m) (constantName n)) := by
  have d : Proof OddName T (.imp (.eq (constantName n) 0) (.eq (constantName m) 0)) := by
    have dd := Proof.mp (Proof.eqSub (constantName n) (constantName m) (.eq (constantName n) 0) (by trivial)) h
    simpa [subst,replaceName,zero_ne_constant] using dd
  have dg := Proof.allIntro 0 (show ¬ OddName 0 by simp [OddName]) d
  have di := Proof.mp (Proof.allInst 0 (constantName n)
    (.imp (.eq (constantName n) 0) (.eq (constantName m) 0)) (by exact ⟨True.intro,True.intro⟩)) dg
  have df : Proof OddName T (.imp (.eq (constantName n) (constantName n)) (.eq (constantName m) (constantName n))) := by
    simpa [subst,replaceName,constant_ne_zero] using di
  exact .mp df (.eqRefl _)

theorem eq_trans {n m k : Nat}
    (h : Proof OddName T (.eq (constantName n) (constantName m)))
    (d : Proof OddName T (.eq (constantName m) (constantName k))) :
    Proof OddName T (.eq (constantName n) (constantName k)) := by
  by_cases e : constantName n = constantName m
  · simpa [e] using d
  · have dd := Proof.mp (Proof.mp (Proof.eqSub (constantName m) (constantName k)
      (.eq (constantName n) (constantName m)) (by trivial)) d) h
    simpa [subst,replaceName,e] using dd

/-- First-coordinate equality replacement works even if the two coordinates
coincide: abstract the unaffected coordinate BEFORE substitution. -/
theorem mem_left {n n' m : Nat}
    (h : Proof OddName T (.eq (constantName n) (constantName n')))
    (d : Proof OddName T (.mem (constantName n) (constantName m))) :
    Proof OddName T (.mem (constantName n') (constantName m)) := by
  have di : Proof OddName T (.imp (.mem (constantName n) 0) (.mem (constantName n') 0)) := by
    have dd := Proof.mp (Proof.eqSub (constantName n) (constantName n') (.mem (constantName n) 0) (by trivial)) h
    simpa [subst,replaceName,zero_ne_constant] using dd
  have dg := Proof.allIntro 0 (show ¬ OddName 0 by simp [OddName]) di
  have dd := Proof.mp (Proof.allInst 0 (constantName m)
    (.imp (.mem (constantName n) 0) (.mem (constantName n') 0)) (by exact ⟨True.intro,True.intro⟩)) dg
  have df : Proof OddName T (.imp (.mem (constantName n) (constantName m)) (.mem (constantName n') (constantName m))) := by
    simpa [subst,replaceName,constant_ne_zero] using dd
  exact .mp df d

theorem mem_right {n m m' : Nat}
    (h : Proof OddName T (.eq (constantName m) (constantName m')))
    (d : Proof OddName T (.mem (constantName n) (constantName m))) :
    Proof OddName T (.mem (constantName n) (constantName m')) := by
  have di : Proof OddName T (.imp (.mem 0 (constantName m)) (.mem 0 (constantName m'))) := by
    have dd := Proof.mp (Proof.eqSub (constantName m) (constantName m') (.mem 0 (constantName m)) (by trivial)) h
    simpa [subst,replaceName,zero_ne_constant] using dd
  have dg := Proof.allIntro 0 (show ¬ OddName 0 by simp [OddName]) di
  have dd := Proof.mp (Proof.allInst 0 (constantName n)
    (.imp (.mem 0 (constantName m)) (.mem 0 (constantName m'))) (by exact ⟨True.intro,True.intro⟩)) dg
  have df : Proof OddName T (.imp (.mem (constantName n) (constantName m)) (.mem (constantName n) (constantName m'))) := by
    simpa [subst,replaceName,constant_ne_zero] using dd
  exact .mp df d

theorem set_replace {n n' : Nat}
    (h : Proof OddName T (.eq (constantName n) (constantName n')))
    (d : Proof OddName T (.set (constantName n))) : Proof OddName T (.set (constantName n')) := by
  have dd := Proof.mp (Proof.mp (Proof.eqSub (constantName n) (constantName n')
    (.set (constantName n)) (by trivial)) h) d
  simpa [subst,replaceName] using dd

theorem false_elim {P : Protection} {p : F} (d : Proof P T .bot) : Proof P T p :=
  .mp (.classical p) (lift d (neg p))

theorem imp_of_negative {P : Protection} {p q : F}
    (hp : ClosedOver P p) (dn : Proof P T (neg p)) : Proof P T (.imp p q) := by
  apply deduction hp
  exact false_elim (.mp (weaken (fun _ h => Or.inl h) dn) (.theory (Or.inr rfl)))

noncomputable def saturatedTheory (A : Stage) : F → Prop := Proof OddName (unionTheory A)

theorem saturation (A : Stage) : Henkin.Saturated (saturatedTheory A) := by
  classical
  refine { noFalse := union_consistent A
           eqRefl := fun _ => .eqRefl _
           eqSymm := fun h => eq_symm h
           eqTrans := fun h d => eq_trans h d
           memCongr := ?_
           setCongr := ?_
           implication := ?_
           allInstance := ?_
           allCounterexample := ?_ }
  · intro n n' m m' hn hm
    exact ⟨fun d => mem_right hm (mem_left hn d),
      fun d => mem_right (eq_symm hm) (mem_left (eq_symm hn) d)⟩
  · intro n n' hn
    exact ⟨set_replace hn,set_replace (eq_symm hn)⟩
  · intro p q σ
    change Proof OddName (unionTheory A) (.imp (instanceOf σ p) (instanceOf σ q)) ↔ _
    constructor
    · exact fun h hp => Proof.mp h hp
    · intro h
      rcases (union_handles A (instanceOf σ p) (instance_parameter σ p)).1 with hp | hn
      · exact lift (h (.theory hp)) (instanceOf σ p)
      · exact imp_of_negative (instance_parameter σ p).1 (.theory hn)
  · intro i p σ n hall
    exact Proof.mp (.allInst (variableName i) (constantName n) _ (Henkin.ground_safe _ _ i n)) hall
  · intro i p σ hn
    let q := ground (put (fun j => constantName (σ j)) i (variableName i)) p
    have handled := (union_handles A (instanceOf σ (.all i p)) (instance_parameter σ (.all i p))).2
      (variableName i) q rfl
    rcases handled with ht | ⟨n,hcounter⟩
    · exact False.elim (hn (.theory ht))
    · exact ⟨n,fun h => union_consistent A (.mp (.theory hcounter) h)⟩

/-- There is now no separate witness-saturation assumption at this
interface. Initial source grounding/conservativity is still required. -/
noncomputable def certificate_of_stage (A : Stage) (T : F → Prop)
    (initial : ∀ p, T p → ∀ σ, Proof OddName A.theory (instanceOf σ p)) : Henkin.Certificate T where
  theory := saturatedTheory A
  saturated := saturation A
  containsInstances := fun p hp σ => weaken (fun _ h => ⟨0,h⟩) (initial p hp σ)

end Holmes.Syntactic.Protected
