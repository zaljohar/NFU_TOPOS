import NFUTopos.DeductiveSyntax

namespace NFUTopos.Deductive
universe u

/- Finite equational derivations. No semantic validity rule is used. -/
theorem Equates.sound {U : Type u} {I : Interpretation U} {v c : Nat → U}
    {g : Context} {a b : T} (h : Equates g a b) (hg : g.holds I v c) :
    a.eval I v c = b.eval I v c := by
  induction h with
  | hyp h => exact hg _ h
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | pair _ _ ih₁ ih₂ => simp only [T.eval,ih₁,ih₂]

/- A finitary classical signed tableau calculus with equality, cut and
    eigenparameter rules. Positive universal instances use named parameters;
    the nameTerm rule supplies names for arbitrary terms. All rules are
    purely syntactic (including the fresh-name condition). -/
theorem Context.holds_cons {U : Type u} (I : Interpretation U) (v c : Nat → U)
    {g : Context} {s : Signed} (hs : s.holds I v c) (hg : g.holds I v c) :
    Context.holds (s::g) I v c := by
  intro t ht
  rcases List.mem_cons.mp ht with h|h
  · subst t; exact hs
  · exact hg t h

theorem Context.holds_fresh {U : Type u} (I : Interpretation U) (v c : Nat → U)
    {g : Context} {k : Nat} (hf : g.fresh k) (x : U) (hg : g.holds I v c) :
    g.holds I v (update c k x) := by
  intro s hs
  have he := s.2.eval_agree I v v c (update c k x) (fun _ _ => rfl)
    (fun j hj => by
      have hjk := hf s hs
      have hn : j ≠ k := by omega
      simp [update,hn])
  have hh := hg s hs
  rcases s with ⟨b,p⟩
  cases b <;> simp_all [Signed.holds]

/- Soundness, by induction on a finite syntactic refutation. -/
theorem Refute.sound {U : Type u} (I : Interpretation U) (v c : Nat → U)
    {g : Context} (h : Refute g) : ¬ g.holds I v c := by
  classical
  induction h generalizing c with
  | clash ht hf => exact fun hg => (hg _ hf) (hg _ ht)
  | bot ht => exact fun hg => hg _ ht
  | eqFalse he hf => exact fun hg => (hg _ hf) (he.sound hg)
  | memClash he₁ he₂ ht hf =>
    intro hg; apply hg _ hf; change I.mem _ _
    rw [← he₁.sound hg, ← he₂.sound hg]; exact hg _ ht
  | setClash he ht hf =>
    intro hg; apply hg _ hf; change I.isSet _
    rw [← he.sound hg]; exact hg _ ht
  | codeClash he₁ he₂ ht hf =>
    intro hg; apply hg _ hf; change I.code _ _
    rw [← he₁.sound hg, ← he₂.sound hg]; exact hg _ ht
  | @cut g p _ _ ht hf =>
    intro hg; by_cases hp : p.eval I v c
    · exact ht c (Context.holds_cons I v c (s := (true,p)) hp hg)
    · exact hf c (Context.holds_cons I v c (s := (false,p)) hp hg)
  | weaken hs _ ih => exact fun hg => ih c (fun s hm => hg s (hs s hm))
  | @impTrue g p q hm _ _ h₁ h₂ =>
    intro hg; have hi : p.eval I v c → q.eval I v c := hg _ hm
    by_cases hp : p.eval I v c
    · exact h₂ c (Context.holds_cons I v c (s := (true,q)) (hi hp) hg)
    · exact h₁ c (Context.holds_cons I v c (s := (false,p)) hp hg)
  | @impFalse g p q hm _ ih =>
    intro hg; have hn : ¬ (p.eval I v c → q.eval I v c) := hg _ hm
    have hp : p.eval I v c := Classical.byContradiction (fun h => hn (fun h' => False.elim (h h')))
    have hq : ¬ q.eval I v c := fun h => hn (fun _ => h)
    exact ih c (Context.holds_cons I v c (s := (true,p)) hp (Context.holds_cons I v c (s := (false,q)) hq hg))
  | @allTrue g i p k hm _ ih =>
    intro hg; have hp : ∀ x, p.eval I (update v i x) c := hg _ hm
    exact ih c (Context.holds_cons I v c (s := (true,p.inst i k)) ((p.eval_inst I v c i k).mpr (hp (c k))) hg)
  | @allFalse g i p k hm hf _ ih =>
    intro hg
    have hn : ¬ ∀ x, p.eval I (update v i x) c := hg _ hm
    obtain ⟨x,hx⟩ : ∃ x, ¬ p.eval I (update v i x) c := by
      by_contra h; exact hn (fun x => Classical.byContradiction (fun hx => h ⟨x,hx⟩))
    let d := update c k x
    have hpb : p.pb ≤ k := hf _ hm
    have he := p.eval_agree I (update v i x) (update v i x) c d (fun _ _ => rfl)
      (fun j hj => by
        have hjk : j ≠ k := by omega
        simp [d,update,hjk])
    have hdx : d k = x := by simp [d,update]
    have hinst : ¬ (p.inst i k).eval I v d := by
      intro h; have hh := (p.eval_inst I v d i k).mp h
      rw [hdx] at hh; exact hx (he.mpr hh)
    exact ih d (Context.holds_cons I v d (s := (false,p.inst i k)) hinst (Context.holds_fresh I v c hf x hg))
  | @nameTerm g t k hf ht _ ih =>
    intro hg
    let x := t.eval I v c
    let d := update c k x
    have he := t.eval_agree I v v c d (fun _ _ => rfl)
      (fun j hj => by
        have hn : j ≠ k := by omega
        simp [d,update,hn])
    have hname : (P.eq (.par k) t).eval I v d := by
      change d k = t.eval I v d
      simpa [d,update,x] using he
    exact ih d (Context.holds_cons I v d (s := (true,P.eq (.par k) t)) hname (Context.holds_fresh I v c hf x hg))

/- A syntactic consistency statement: no finite signed subcontext of the
    theory has a tableau refutation. No quantification over models. -/
theorem consistent_of_model {U : Type u} (I : Interpretation U) (v c : Nat → U)
    {G : Signed → Prop} (h : ∀ s, G s → s.holds I v c) : Consistent G := by
  intro g hg hr; exact hr.sound I v c (fun s hs => h s (hg s hs))

end NFUTopos.Deductive
