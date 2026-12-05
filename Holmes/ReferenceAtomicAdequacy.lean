import Holmes.SyntacticConsistency
import Holmes.ReferenceBridge

/-! First adequacy lemmas for the independently written target syntax.
The comparison is on the actual NFU subtype. This deliberately stops short
of claiming satisfaction of the complete reconstruction/ETCS sentence. -/
namespace Holmes.RankData
open Holmes.ReferenceTargetSyntax
open Holmes.ModelTheory.ZCSourceSyntax.Relational
universe u
variable {U : Type u} (D : RankData U)

abbrev RefEval (ρ : Val D.Ambient) (p : NFUFormula) : Prop :=
  eval D.ambientMember D.ambientSet ρ p

theorem reference_eval_agrees (ρ : Val D.Ambient) (p : NFUFormula) :
    D.RefEval ρ p ↔ D.ambientEval ρ p := by
  induction p generalizing ρ with
  | eq | mem | set | bot => rfl
  | imp p q hp hq => exact imp_congr (hp ρ) (hq ρ)
  | all i p ih => exact forall_congr' (fun x => ih (put ρ i x))

theorem reference_member_sethood (ρ : Val D.Ambient) :
    D.RefEval ρ membershipSethood := by
  change ∀ x a : D.Ambient, D.Bmem x.val a.val → D.BSet a.val
  exact fun x a h => h.2

theorem reference_extensionality (ρ : Val D.Ambient) :
    D.RefEval ρ extensionality := by
  change ∀ a b : D.Ambient,
    D.RefEval (put (put ρ 0 a) 1 b)
      (conj (.set 0) (conj (.set 1) (.all 2 (iff (.mem 2 0) (.mem 2 1))))) → a = b
  intro a b h
  simp only [eval_conj] at h
  have ha : D.BSet a.val := h.1
  have hb : D.BSet b.val := h.2.1
  have eqmem (x : D.Ambient) : D.Bmem x.val a.val ↔ D.Bmem x.val b.val := by
    have h' := h.2.2 x
    exact (eval_iff D.ambientMember D.ambientSet _ _ _).1 h'
  apply Subtype.ext
  apply D.b_ext ha hb
  intro x
  constructor
  · intro hx
    exact (eqmem ⟨x,D.bmem_in hx⟩).1 hx
  · intro hx
    exact (eqmem ⟨x,D.bmem_in hx⟩).2 hx

/-- Actual unordered-pair values in the NFU subtype. -/
def ambientUPair (a b : D.Ambient) : D.Ambient :=
  ⟨D.Bupair a.val b.val,D.bset_in (D.b_upair_spec a.property b.property).1⟩

def ambientPair (a b : D.Ambient) : D.Ambient :=
  D.ambientUPair (D.ambientUPair a a) (D.ambientUPair a b)

theorem ambientUPair_set (a b : D.Ambient) : D.ambientSet (D.ambientUPair a b) :=
  (D.b_upair_spec a.property b.property).1

theorem ambientUPair_members (a b x : D.Ambient) :
    D.ambientMember x (D.ambientUPair a b) ↔ x = a ∨ x = b := by
  rw [ambientMember,ambientUPair]
  exact ((D.b_upair_spec a.property b.property).2 x.val).trans
    ⟨fun h => h.elim (Or.inl ∘ Subtype.ext) (Or.inr ∘ Subtype.ext),
     fun h => h.elim (Or.inl ∘ congrArg Subtype.val) (Or.inr ∘ congrArg Subtype.val)⟩

theorem ambientUPair_unique (a b p : D.Ambient) :
    D.ambientSet p ∧ (∀ x : D.Ambient, D.ambientMember x p ↔ x = a ∨ x = b) ↔
      p = D.ambientUPair a b := by
  constructor
  · rintro ⟨hp,hm⟩
    apply Subtype.ext
    apply D.b_ext hp (D.ambientUPair_set a b)
    intro x
    constructor
    · intro hx
      let z : D.Ambient := ⟨x,D.bmem_in hx⟩
      exact (D.ambientUPair_members a b z).2 ((hm z).1 hx)
    · intro hx
      let z : D.Ambient := ⟨x,D.bmem_in hx⟩
      exact (hm z).2 ((D.ambientUPair_members a b z).1 hx)
  · rintro rfl
    exact ⟨D.ambientUPair_set a b,D.ambientUPair_members a b⟩

/-- Freshness conditions prevent an inserted quantifier from capturing
    the live indices a, b, p. -/
theorem reference_upair (ρ : Val D.Ambient) (a b p n : Nat)
    (ha : a < n) (hb : b < n) (hp : p < n) :
    D.RefEval ρ (UPair a b p n) ↔ ρ p = D.ambientUPair (ρ a) (ρ b) := by
  have ha' : a ≠ n := by omega
  have hb' : b ≠ n := by omega
  have hp' : p ≠ n := by omega
  change D.RefEval ρ (conj (.set p) (.all n (iff (.mem n p) (disj (.eq n a) (.eq n b))))) ↔ _
  simp only [RefEval,eval_conj]
  rw [← D.ambientUPair_unique]
  apply and_congr Iff.rfl
  change (∀ x : D.Ambient, D.RefEval (put ρ n x) (iff (.mem n p) (disj (.eq n a) (.eq n b)))) ↔ _
  apply forall_congr'
  intro x
  simp only [RefEval,eval_iff,eval_disj]
  simp [RefEval,eval,put,ha',hb',hp']

theorem reference_pair (ρ : Val D.Ambient) (a b p n : Nat)
    (ha : a < n) (hb : b < n) (hp : p < n) :
    D.RefEval ρ (Pair a b p n) ↔ ρ p = D.ambientPair (ρ a) (ρ b) := by
  simp only [Pair,exF,andF,RefEval,eval_ex,eval_conj]
  have aux (x y : D.Ambient) :
    (D.RefEval (put (put ρ n x) (n+1) y) (UPair a a n (n+2)) ∧
     D.RefEval (put (put ρ n x) (n+1) y) (UPair a b (n+1) (n+2)) ∧
     D.RefEval (put (put ρ n x) (n+1) y) (UPair n (n+1) p (n+2))) ↔
      x = D.ambientUPair (ρ a) (ρ a) ∧ y = D.ambientUPair (ρ a) (ρ b) ∧
        ρ p = D.ambientUPair x y := by
    rw [D.reference_upair _ _ _ _ _ (by omega) (by omega) (by omega),
        D.reference_upair _ _ _ _ _ (by omega) (by omega) (by omega),
        D.reference_upair _ _ _ _ _ (by omega) (by omega) (by omega)]
    have h1 : a ≠ n := by omega
    have h2 : a ≠ n+1 := by omega
    have h3 : b ≠ n := by omega
    have h4 : b ≠ n+1 := by omega
    have h5 : p ≠ n := by omega
    have h6 : p ≠ n+1 := by omega
    have h7 : n ≠ n+1 := by omega
    simp [put,h1,h2,h3,h4,h5,h6,h7]
  constructor
  · rintro ⟨x,y,h⟩
    obtain ⟨hx,hy,hz⟩ := (aux x y).1 h
    simpa [ambientPair,hx,hy] using hz
  · intro h
    exact ⟨_,_,(aux _ _).2 ⟨rfl,rfl,h⟩⟩

theorem reference_edge (ρ : Val D.Ambient) (g a b n : Nat)
    (hg : g < n) (ha : a < n) (hb : b < n) :
    D.RefEval ρ (Edge g a b n) ↔ D.BEdge (ρ g).val (ρ a).val (ρ b).val := by
  change D.RefEval ρ (ex n (conj (Pair a b n (n+1)) (.mem n g))) ↔ _
  simp only [RefEval,eval_ex]
  have aux (x : D.Ambient) :
    D.RefEval (put ρ n x) (conj (Pair a b n (n+1)) (.mem n g)) ↔
      x = D.ambientPair (ρ a) (ρ b) ∧ D.Bmem x.val (ρ g).val := by
    simp only [RefEval,eval_conj]
    change D.RefEval (put ρ n x) (Pair a b n (n+1)) ∧ D.RefEval (put ρ n x) (.mem n g) ↔ _
    rw [D.reference_pair _ _ _ _ _ (by omega) (by omega) (by omega)]
    have h1 : a ≠ n := by omega
    have h2 : b ≠ n := by omega
    have h3 : g ≠ n := by omega
    simp [RefEval,eval,ambientMember,put,h1,h2,h3]
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨hx,he⟩ := (aux x).1 h
    rw [hx] at he
    exact he
  · intro h
    exact ⟨_,(aux _).2 ⟨rfl,h⟩⟩

end Holmes.RankData
