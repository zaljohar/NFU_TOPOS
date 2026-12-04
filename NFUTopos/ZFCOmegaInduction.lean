import NFUTopos.ZFCOrdinal

namespace NFUTopos
namespace ZFNatural
universe u
variable {W : Type u} {m : W → W → Prop}
open ZFOrdinal

/-- The full internal induction schema for the pure first-order language.
    The induction formula can have arbitrary parameters and quantifiers.
    Its extension is formed using the frozen ZFC Separation axiom. -/
theorem formula_induction (h : ZFCAxioms m) {O : W} (hO : IsOmega m O)
    (p : ZFFormula) (v : Nat → W) (i : Nat)
    (base : p.eval m (update v i (zero h)))
    (step : ∀ x, m x O → p.eval m (update v i x) →
      p.eval m (update v i (succ h x))) :
    ∀ x, m x O → p.eval m (update v i x) := by
  obtain ⟨B,hB⟩ := h.separation p v i O
  have hind : IsInductive m B := by
    refine ⟨⟨zero h,(hB _).mpr ⟨numeral_in_inductive h hO.1 0,base⟩,zero_spec h⟩,?_⟩
    intro x hx
    obtain ⟨hxO,hxP⟩ := (hB x).mp hx
    obtain ⟨y,hy,hys⟩ := hO.1.2 x hxO
    have he := succ_unique h hys (succ_spec h x)
    refine ⟨succ h x,(hB _).mpr ⟨he ▸ hy,step x hxO hxP⟩,succ_spec h x⟩
  intro x hx
  exact ((hB x).mp (hO.2 B hind x hx)).2

/-- Every natural number of the internal model is an ordinal. -/
theorem omega_member_ordinal (h : ZFCAxioms m) {O : W} (hO : IsOmega m O) :
    ∀ x, m x O → Ordinal m x := by
  have hb : ordinalCode.eval m (update (fun _ => O) 0 (zero h)) := by
    apply (eval_ordinalCode m _).mpr
    simpa [update] using empty_ordinal (zero_spec h)
  have hs (x : W) (_ : m x O) (hx : ordinalCode.eval m (update (fun _ => O) 0 x)) :
      ordinalCode.eval m (update (fun _ => O) 0 (succ h x)) := by
    have hx' : Ordinal m x := by simpa [update] using (eval_ordinalCode m _).mp hx
    apply (eval_ordinalCode m _).mpr
    simpa [update] using successor_ordinal hx' (succ_spec h x)
  intro x hx
  have hh := formula_induction h hO ordinalCode (fun _ => O) 0 hb hs x hx
  simpa [update] using (eval_ordinalCode m _).mp hh

/-- The least inductive set is transitive. This is again an internal
    induction instance, not an induction over external natural numbers. -/
theorem omega_transitive (h : ZFCAxioms m) {O : W} (hO : IsOmega m O) :
    Transitive m O := by
  let p : ZFFormula := .all 2 (.imp (.mem 2 0) (.mem 2 1))
  have hp (x : W) : p.eval m (update (fun _ => O) 0 x) ↔ (∀ y, m y x → m y O) := by
    simp [p,update]
  have hb : p.eval m (update (fun _ => O) 0 (zero h)) := by
    apply (hp _).mpr
    intro x hx; exact False.elim (zero_spec h x hx)
  have hs (x : W) (hxO : m x O) (hx : p.eval m (update (fun _ => O) 0 x)) :
      p.eval m (update (fun _ => O) 0 (succ h x)) := by
    apply (hp _).mpr
    intro y hy
    rcases (succ_spec h x y).mp hy with hy | rfl
    · exact (hp x).mp hx y hy
    · exact hxO
  intro x y hx hy
  exact (hp x).mp (formula_induction h hO p (fun _ => O) 0 hb hs x hx) y hy

theorem omega_ordinal (h : ZFCAxioms m) {O : W} (hO : IsOmega m O) : Ordinal m O := by
  refine ⟨omega_transitive h hO,?_,?_⟩
  · intro x hx; exact (omega_member_ordinal h hO x hx).1
  · intro x y hx hy
    exact compare h (omega_member_ordinal h hO x hx) (omega_member_ordinal h hO y hy)

/-- Every internal natural is either zero or an internal successor.
    Crucially this theorem does not claim that all naturals are standard. -/
theorem omega_zero_or_succ (h : ZFCAxioms m) {O : W} (hO : IsOmega m O) :
    ∀ x, m x O → x = zero h ∨ ∃ y, m y O ∧ IsSucc m y x := by
  let p : ZFFormula := (.eq 0 2 : ZFFormula).disj
    (ZFFormula.ex 3 ((ZFFormula.mem 3 1).conj
      (.all 4 ((ZFFormula.mem 4 0).iff ((ZFFormula.mem 4 3).disj (.eq 4 3))))))
  let v : Nat → W := fun k => if k = 2 then zero h else O
  have hp (x : W) : p.eval m (update v 0 x) ↔
      x = zero h ∨ ∃ y, m y O ∧ IsSucc m y x := by
    simp [p,v,IsSucc,update]
  have hb := (hp _).mpr (Or.inl rfl)
  have hs (x : W) (hxO : m x O) (_ : p.eval m (update v 0 x)) :
      p.eval m (update v 0 (succ h x)) :=
    (hp _).mpr (Or.inr ⟨x,hxO,succ_spec h x⟩)
  intro x hx
  exact (hp x).mp (formula_induction h hO p v 0 hb hs x hx)

theorem nonstandard_above (h : ZFCAxioms m) {O k : W} (hO : IsOmega m O)
    (hk : m k O) (hns : ∀ n, k ≠ numeral h n) (n : Nat) : m (numeral h n) k := by
  rcases compare h (omega_member_ordinal h hO k hk) (numeral_ordinal h n) with he | hl | hg
  · exact False.elim (hns n he)
  · obtain ⟨i,_,he⟩ := member_numeral h n hl
    exact False.elim (hns i he)
  · exact hg

/-- Overspill for every pure first-order formula with arbitrary parameters.
    The nonstandard witness is obtained by Foundation on a genuine
    internal Separation set; no external collection is used as a set. -/
theorem formula_overspill (h : ZFCAxioms m) {O c : W} (hO : IsOmega m O)
    (hc : m c O) (hcns : ∀ n, c ≠ numeral h n)
    (p : ZFFormula) (v : Nat → W) (i : Nat)
    (hstd : ∀ n, p.eval m (update v i (numeral h n))) :
    ∃ k, m k O ∧ (∀ n, m (numeral h n) k) ∧ p.eval m (update v i k) := by
  classical
  by_contra hn
  have hbad (x : W) (hx : m x O) (hns : ∀ n, x ≠ numeral h n) :
      ¬ p.eval m (update v i x) := by
    intro hp
    exact hn ⟨x,hx,nonstandard_above h hO hx hns,hp⟩
  obtain ⟨B,hB⟩ := h.separation p.neg v i O
  have hb (x : W) : m x B ↔ m x O ∧ ¬ p.eval m (update v i x) := by
    simpa using hB x
  obtain ⟨k,hk,hmin⟩ := h.foundation B ⟨c,(hb c).mpr ⟨hc,hbad c hc hcns⟩⟩
  obtain ⟨hkO,hkp⟩ := (hb k).mp hk
  have hkns (n : Nat) : k ≠ numeral h n := by
    intro he
    exact hkp (he.symm ▸ hstd n)
  rcases omega_zero_or_succ h hO k hkO with hz | ⟨l,hl,hls⟩
  · exact hkns 0 hz
  · have hlns (n : Nat) : l ≠ numeral h n := by
      intro he
      have hspec : IsSucc m (numeral h n) k := he ▸ hls
      exact hkns (n+1) (succ_unique h hspec (succ_spec h _))
    have hlk : m l k := (hls l).mpr (Or.inr rfl)
    exact hmin l hlk ((hb l).mpr ⟨hl,hbad l hl hlns⟩)

end ZFNatural
end NFUTopos
