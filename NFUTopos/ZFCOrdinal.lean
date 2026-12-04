import NFUTopos.ZFCNatural

namespace NFUTopos
namespace ZFOrdinal
universe u
variable {W : Type u} (m : W → W → Prop)

/-- Internal subsethood, transitivity and the von Neumann ordinal predicate.
    The latter is equivalent, in ZF with Foundation, to a transitive set
    well-ordered by membership. No external well-foundedness is asserted. -/
def Subset (a b : W) : Prop := ∀ x, m x a → m x b
def Transitive (a : W) : Prop := ∀ x y, m x a → m y x → m y a
def Ordinal (a : W) : Prop := Transitive m a ∧
  (∀ x, m x a → Transitive m x) ∧
  ∀ x y, m x a → m y a → x = y ∨ m x y ∨ m y x

def transitiveCode : ZFFormula :=
  .all 1 (.all 2 (.imp (.mem 1 0) (.imp (.mem 2 1) (.mem 2 0))))

def ordinalMembersCode : ZFFormula :=
  .all 1 (.imp (.mem 1 0)
    (.all 2 (.all 3 (.imp (.mem 2 1) (.imp (.mem 3 2) (.mem 3 1))))))

def ordinalLinearCode : ZFFormula :=
  .all 1 (.all 2 (.imp (.mem 1 0) (.imp (.mem 2 0)
    ((ZFFormula.eq 1 2).disj ((ZFFormula.mem 1 2).disj (.mem 2 1))))))

def ordinalCode : ZFFormula := transitiveCode.conj
  (ordinalMembersCode.conj ordinalLinearCode)

@[simp] theorem eval_transitiveCode (v : Nat → W) :
    transitiveCode.eval m v ↔ Transitive m (v 0) := by
  simp [transitiveCode,Transitive,update]

@[simp] theorem eval_ordinalCode (v : Nat → W) :
    ordinalCode.eval m v ↔ Ordinal m (v 0) := by
  simp [ordinalCode,ordinalMembersCode,ordinalLinearCode,Ordinal,Transitive,update]

variable {m}
open ZFNatural

theorem empty_ordinal {e : W} (he : IsEmpty m e) : Ordinal m e := by
  refine ⟨?_,?_,?_⟩
  · intro x y hx _; exact False.elim (he x hx)
  · intro x hx; exact False.elim (he x hx)
  · intro x y hx _; exact False.elim (he x hx)

theorem member_ordinal {a b : W} (hb : Ordinal m b) (hab : m a b) : Ordinal m a := by
  refine ⟨hb.2.1 a hab,?_,?_⟩
  · intro x hx; exact hb.2.1 x (hb.1 a x hab hx)
  · intro x y hx hy
    exact hb.2.2 x y (hb.1 a x hab hx) (hb.1 a y hab hy)

theorem successor_ordinal {a b : W} (ha : Ordinal m a) (hb : IsSucc m a b) :
    Ordinal m b := by
  refine ⟨?_,?_,?_⟩
  · intro x y hx hy
    apply (hb y).mpr
    rcases (hb x).mp hx with hx | rfl
    · exact Or.inl (ha.1 x y hx hy)
    · exact Or.inl hy
  · intro x hx
    rcases (hb x).mp hx with hx | rfl
    · exact ha.2.1 x hx
    · exact ha.1
  · intro x y hx hy
    rcases (hb x).mp hx with hx | rfl <;> rcases (hb y).mp hy with hy | rfl
    · exact ha.2.2 x y hx hy
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr hy)
    · exact Or.inl rfl

/-- A proper initial ordinal subset is a member. Foundation is used only
    on the internal set obtained by separating b minus a. -/
theorem proper_subset_mem (h : ZFCAxioms m) {a b : W}
    (ha : Ordinal m a) (hb : Ordinal m b) (hab : Subset m a b)
    (hne : a ≠ b) : m a b := by
  classical
  have hd : ∃ x, m x b ∧ ¬ m x a := by
    by_contra hn
    apply hne
    apply h.extensionality
    intro x
    refine ⟨hab x,?_⟩
    intro hx
    by_contra hxa
    exact hn ⟨x,hx,hxa⟩
  obtain ⟨d,hddef⟩ := h.separation ((ZFFormula.mem 0 1).neg) (fun _ => a) 0 b
  have hdmem (x : W) : m x d ↔ m x b ∧ ¬ m x a := by
    simpa [update] using hddef x
  obtain ⟨x,hx⟩ := hd
  obtain ⟨c,hcd,hmin⟩ := h.foundation d ⟨x,(hdmem x).mpr hx⟩
  have hc := (hdmem c).mp hcd
  have e : c = a := by
    apply h.extensionality
    intro z
    constructor
    · intro hz
      have hzb : m z b := hb.1 c z hc.1 hz
      by_contra hza
      exact hmin z hz ((hdmem z).mpr ⟨hzb,hza⟩)
    · intro hz
      rcases hb.2.2 z c (hab z hz) hc.1 with he | hzlt | hclt
      · exact False.elim (hc.2 (he ▸ hz))
      · exact hzlt
      · exact False.elim (hc.2 (ha.1 z c hz hclt))
  exact e ▸ hc.1

/-- Ordinal comparison in an arbitrary internal ZFC model. Intersection
    is obtained by an actual Separation instance, not external subset choice. -/
theorem compare (h : ZFCAxioms m) {a b : W}
    (ha : Ordinal m a) (hb : Ordinal m b) : a = b ∨ m a b ∨ m b a := by
  classical
  obtain ⟨c,hc⟩ := h.separation (.mem 0 1) (fun _ => b) 0 a
  have hi (x : W) : m x c ↔ m x a ∧ m x b := by
    simpa [update] using hc x
  have hca : Subset m c a := fun x hx => ((hi x).mp hx).1
  have hcb : Subset m c b := fun x hx => ((hi x).mp hx).2
  have hco : Ordinal m c := by
    refine ⟨?_,?_,?_⟩
    · intro x y hx hy
      exact (hi y).mpr ⟨ha.1 x y (hca x hx) hy,hb.1 x y (hcb x hx) hy⟩
    · intro x hx; exact ha.2.1 x (hca x hx)
    · intro x y hx hy; exact ha.2.2 x y (hca x hx) (hca y hy)
  by_cases ea : c = a
  · by_cases eb : c = b
    · exact Or.inl (ea.symm.trans eb)
    · exact Or.inr (Or.inl (ea ▸ proper_subset_mem h hco hb hcb eb))
  · by_cases eb : c = b
    · exact Or.inr (Or.inr (eb ▸ proper_subset_mem h hco ha hca ea))
    · have h1 := proper_subset_mem h hco ha hca ea
      have h2 := proper_subset_mem h hco hb hcb eb
      exact False.elim (no_self_mem h c ((hi c).mpr ⟨h1,h2⟩))

theorem numeral_ordinal (h : ZFCAxioms m) (n : Nat) : Ordinal m (numeral h n) := by
  induction n with
  | zero => exact empty_ordinal (zero_spec h)
  | succ n ih => exact successor_ordinal ih (succ_spec h _)

/-- Every member of a standard numeral is a standard smaller numeral.
    This assertion is external, by induction on the standard index. -/
theorem member_numeral (h : ZFCAxioms m) (n : Nat) {x : W}
    (hx : m x (numeral h n)) : ∃ k : Nat, k < n ∧ x = numeral h k := by
  induction n with
  | zero => exact False.elim (zero_spec h x hx)
  | succ n ih =>
    rcases (succ_spec h (numeral h n) x).mp hx with hx | hx
    · obtain ⟨k,hk,he⟩ := ih hx
      exact ⟨k,by omega,he⟩
    · exact ⟨n,by omega,hx⟩

end ZFOrdinal
end NFUTopos
