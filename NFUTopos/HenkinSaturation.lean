import NFUTopos.DeductiveEncoding

namespace NFUTopos.Deductive

/- Countable Henkin construction for the explicit finitary calculus.
   All added assumptions are finite at each stage; the original theory
   is parameter-free. This is what makes eigenparameter choices legitimate. -/
def Extend (G : Signed → Prop) (s : Signed) (t : Signed) : Prop := t = s ∨ G t

def WithExtras (G : Signed → Prop) (l : Context) (s : Signed) : Prop := G s ∨ s ∈ l

theorem extend_mono {G H : Signed → Prop} (h : ∀ s, G s → H s) (a : Signed) :
    ∀ s, Extend G a s → Extend H a s := by
  intro s hs; exact hs.elim Or.inl (fun hh => Or.inr (h s hh))

theorem Consistent.mono {G H : Signed → Prop} (h : Consistent H) (hg : ∀ s, G s → H s) :
    Consistent G := fun l hl => h l (fun s hs => hg s (hl s hs))

theorem notConsistent {G : Signed → Prop} (h : ¬ Consistent G) :
    ∃ l : Context, (∀ s ∈ l, G s) ∧ Refute l := by
  classical
  by_contra hn
  apply h
  intro l hl hr
  exact hn ⟨l,hl,hr⟩

theorem extend_decide {G : Signed → Prop} (h : Consistent G) (p : P) :
    Consistent (Extend G (true,p)) ∨ Consistent (Extend G (false,p)) := by
  classical
  by_cases ht : Consistent (Extend G (true,p))
  · exact Or.inl ht
  · right
    by_contra hf
    obtain ⟨l,hl,hr⟩ := notConsistent ht
    obtain ⟨r,hr',hs⟩ := notConsistent hf
    let g : Context := l.filter (fun s => decide (s ≠ (true,p))) ++ r.filter (fun s => decide (s ≠ (false,p)))
    have hg : ∀ s ∈ g, G s := by
      intro s hmem
      rcases List.mem_append.mp hmem with hmem|hmem
      · have hh := List.mem_filter.mp hmem
        exact (hl s hh.1).resolve_left (by simpa using hh.2)
      · have hh := List.mem_filter.mp hmem
        exact (hr' s hh.1).resolve_left (by simpa using hh.2)
    apply h g hg
    apply Refute.cut (p := p)
    · apply Refute.weaken _ hr
      intro s hmem; by_cases he : s = (true,p)
      · simp [he]
      · apply List.mem_cons.mpr; right
        exact List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨hmem,by simp [he]⟩))
    · apply Refute.weaken _ hs
      intro s hmem; by_cases he : s = (false,p)
      · simp [he]
      · apply List.mem_cons.mpr; right
        exact List.mem_append.mpr (Or.inr (List.mem_filter.mpr ⟨hmem,by simp [he]⟩))

-- Explicit finite bounds, using only the external natural numbers.
def contextBound : Context → Nat
  | [] => 0
  | s::l => max s.2.pb (contextBound l)

theorem contextBound_le {l : Context} {s : Signed} (h : s ∈ l) : s.2.pb ≤ contextBound l := by
  induction l with
  | nil => simp at h
  | cons t l ih =>
    rcases List.mem_cons.mp h with h|h
    · subst t; exact Nat.le_max_left _ _
    · exact (ih h).trans (Nat.le_max_right _ _)

theorem withExtras_bound {G : Signed → Prop} (hG : ∀ s, G s → s.2.pb = 0)
    (l : Context) {s : Signed} (hs : WithExtras G l s) : s.2.pb ≤ contextBound l := by
  rcases hs with h|h
  · rw [hG s h]; exact Nat.zero_le _
  · exact contextBound_le h

theorem extend_witness {G : Signed → Prop} (h : Consistent G) {i k : Nat} {p : P}
    (ha : G (false,P.all i p)) (hf : ∀ s, G s → s.2.pb ≤ k) :
    Consistent (Extend G (false,p.inst i k)) := by
  classical
  intro l hl hr
  let s : Signed := (false,p.inst i k)
  let g : Context := (false,P.all i p) :: l.filter (fun t => decide (t ≠ s))
  have hg : ∀ t ∈ g, G t := by
    intro t ht
    rcases List.mem_cons.mp ht with ht|ht
    · simpa [ht] using ha
    · have hh := List.mem_filter.mp ht
      exact (hl t hh.1).resolve_left (by simpa [s] using hh.2)
  apply h g hg
  apply Refute.allFalse (i:=i) (p:=p) (k:=k)
  · simp [g]
  · exact fun t ht => hf t (hg t ht)
  · apply Refute.weaken _ hr
    intro t ht; by_cases e : t = s
    · simp [e,s]
    · apply List.mem_cons.mpr; right
      exact List.mem_cons.mpr (Or.inr (List.mem_filter.mpr ⟨ht,by simp [e]⟩))

theorem extend_name {G : Signed → Prop} (h : Consistent G) (t : T) (k : Nat)
    (hf : ∀ s, G s → s.2.pb ≤ k) (ht : t.pb ≤ k) :
    Consistent (Extend G (true,P.eq (.par k) t)) := by
  classical
  intro l hl hr
  let s : Signed := (true,P.eq (.par k) t)
  let g : Context := l.filter (fun t => decide (t ≠ s))
  have hg : ∀ u ∈ g, G u := by
    intro u hu
    have hh := List.mem_filter.mp hu
    exact (hl u hh.1).resolve_left (by simpa [s] using hh.2)
  apply h g hg
  apply Refute.nameTerm (t:=t) (k:=k) (fun u hu => hf u (hg u hu)) ht
  apply Refute.weaken _ hr
  intro u hu; by_cases e : u = s
  · simp [e,s]
  · exact List.mem_cons.mpr (Or.inr (List.mem_filter.mpr ⟨hu,by simp [e]⟩))

theorem consistent_cons {G : Signed → Prop} {l : Context} {s : Signed}
    (h : Consistent (Extend (WithExtras G l) s)) : Consistent (WithExtras G (s::l)) := by
  apply h.mono
  intro u hu
  rcases hu with hu|hu
  · exact Or.inr (Or.inl hu)
  · rcases List.mem_cons.mp hu with hu|hu
    · exact Or.inl hu
    · exact Or.inr (Or.inr hu)

noncomputable def decideSign (G : Signed → Prop) (p : P) : Bool := by
  classical
  exact if Consistent (Extend G (true,p)) then true else false

theorem decideSign_consistent {G : Signed → Prop} (h : Consistent G) (p : P) :
    Consistent (Extend G (decideSign G p,p)) := by
  classical
  rcases extend_decide h p with ht|hf
  · simpa [decideSign,ht] using ht
  · by_cases ht : Consistent (Extend G (true,p))
    · simpa [decideSign,ht] using ht
    · simpa [decideSign,ht] using hf

noncomputable def decideList (G : Signed → Prop) (l : Context) (p : P) : Context :=
  (decideSign (WithExtras G l) p,p)::l

/-- A negative universal is immediately supplied a fresh counterexample. -/
def witnessList (b : Bool) (p : P) (l : Context) : Context :=
  match b,p with
  | false,.all i q => (false,q.inst i (contextBound l))::l
  | _,_ => l

theorem witnessList_consistent {G : Signed → Prop} (hG : ∀ s, G s → s.2.pb = 0)
    (l : Context) (p : P) (b : Bool) (h : Consistent (WithExtras G ((b,p)::l))) :
    Consistent (WithExtras G (witnessList b p ((b,p)::l))) := by
  cases b <;> cases p <;> try exact h
  apply consistent_cons
  apply extend_witness h
  · exact Or.inr (by simp)
  · exact fun s hs => withExtras_bound hG _ hs

def nameList (l : Context) (t : T) : Context :=
  (true,P.eq (.par (max (contextBound l) t.pb)) t)::l

theorem nameList_consistent {G : Signed → Prop} (hG : ∀ s, G s → s.2.pb = 0)
    (l : Context) (t : T) (h : Consistent (WithExtras G l)) :
    Consistent (WithExtras G (nameList l t)) := by
  apply consistent_cons
  apply extend_name h
  · exact fun s hs => (withExtras_bound hG _ hs).trans (Nat.le_max_left _ _)
  · exact Nat.le_max_right _ _

-- Encodable is the syntactic enumeration, not an enumeration of models.
def enumP (n : Nat) : P := (Encodable.decode (α := P) n).getD .bot
def enumT (n : Nat) : T := (Encodable.decode (α := T) n).getD (.par 0)
@[simp] theorem enumP_encode (p : P) : enumP (Encodable.encode p) = p := by simp [enumP]
@[simp] theorem enumT_encode (t : T) : enumT (Encodable.encode t) = t := by simp [enumT]

noncomputable def stages (G : Signed → Prop) : Nat → Context
  | 0 => []
  | n+1 =>
    let l := stages G n
    let p := enumP n
    let b := decideSign (WithExtras G l) p
    nameList (witnessList b p ((b,p)::l)) (enumT n)

theorem stages_consistent {G : Signed → Prop} (hG : ∀ s, G s → s.2.pb = 0)
    (h : Consistent G) (n : Nat) : Consistent (WithExtras G (stages G n)) := by
  induction n with
  | zero => exact h.mono (fun s hs => hs.resolve_right (by simp [stages]))
  | succ n ih =>
    unfold stages
    apply nameList_consistent hG
    apply witnessList_consistent hG
    exact consistent_cons (decideSign_consistent ih _)

theorem witnessList_mono (b : Bool) (p : P) (l : Context) :
    ∀ s ∈ l, s ∈ witnessList b p l := by
  intro s hs; cases b <;> cases p <;> simp [witnessList,hs]

theorem stages_step (G : Signed → Prop) (n : Nat) : ∀ s ∈ stages G n, s ∈ stages G (n+1) := by
  intro s hs
  unfold stages
  apply List.mem_cons.mpr; right
  apply witnessList_mono
  exact List.mem_cons.mpr (Or.inr hs)

theorem stages_mono (G : Signed → Prop) {n m : Nat} (h : n ≤ m) :
    ∀ s ∈ stages G n, s ∈ stages G m := by
  induction h with
  | refl => exact fun _ h => h
  | step h ih => exact fun s hs => stages_step G _ s (ih s hs)

def Saturated (G : Signed → Prop) (s : Signed) : Prop := G s ∨ ∃ n, s ∈ stages G n

theorem finite_bound {G : Signed → Prop} (l : Context) (h : ∀ s ∈ l, Saturated G s) :
    ∃ n, ∀ s ∈ l, WithExtras G (stages G n) s := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons s l ih =>
    obtain ⟨n,hn⟩ := ih (fun t ht => h t (List.mem_cons.mpr (Or.inr ht)))
    rcases h s (by simp) with hs|⟨m,hm⟩
    · exact ⟨n,fun t ht => (List.mem_cons.mp ht).elim (fun e => Or.inl (e.symm ▸ hs)) (hn t)⟩
    · refine ⟨max n m,?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with ht|ht
      · subst t; exact Or.inr (stages_mono G (Nat.le_max_right _ _) s hm)
      · exact (hn t ht).elim Or.inl (fun hh => Or.inr (stages_mono G (Nat.le_max_left _ _) t hh))

theorem saturated_consistent {G : Signed → Prop} (hG : ∀ s, G s → s.2.pb = 0)
    (h : Consistent G) : Consistent (Saturated G) := by
  intro l hl hr
  obtain ⟨n,hn⟩ := finite_bound l hl
  exact stages_consistent hG h n l hn hr

theorem saturation_decides (G : Signed → Prop) (p : P) :
    Saturated G (true,p) ∨ Saturated G (false,p) := by
  let n := Encodable.encode p
  let l := stages G n
  let b := decideSign (WithExtras G l) p
  have hm : (b,p) ∈ stages G (n+1) := by
    unfold stages
    simp only [n,enumP_encode]
    apply List.mem_cons.mpr; right
    apply witnessList_mono
    simp [b,l,n]
  cases hb : b with
  | false => exact Or.inr (Or.inr ⟨n+1,hb ▸ hm⟩)
  | true => exact Or.inl (Or.inr ⟨n+1,hb ▸ hm⟩)

theorem saturation_names (G : Signed → Prop) (t : T) :
    ∃ k, Saturated G (true,P.eq (.par k) t) := by
  let n := Encodable.encode t
  let l := stages G n
  let p := enumP n
  let b := decideSign (WithExtras G l) p
  let w := witnessList b p ((b,p)::l)
  refine ⟨max (contextBound w) t.pb,Or.inr ⟨n+1,?_⟩⟩
  unfold stages
  simp [nameList,n,l,p,b,w]

theorem no_both {G : Signed → Prop} (h : Consistent G) {p : P} :
    ¬ (G (true,p) ∧ G (false,p)) := by
  intro hh
  apply h [(true,p),(false,p)] (by intro s hs; simp at hs; rcases hs with e|e <;> simp [e,hh.1,hh.2])
  exact Refute.clash (p := p) (by simp) (by simp)

theorem saturation_witness {G : Signed → Prop} (hG : ∀ s, G s → s.2.pb = 0)
    (h : Consistent G) {i : Nat} {p : P} (hf : Saturated G (false,P.all i p)) :
    ∃ k, Saturated G (false,p.inst i k) := by
  let q := P.all i p
  let n := Encodable.encode q
  let l := stages G n
  let b := decideSign (WithExtras G l) q
  have hm : (b,q) ∈ stages G (n+1) := by
    unfold stages
    simp only [n,enumP_encode]
    apply List.mem_cons.mpr; right
    apply witnessList_mono
    simp [b,l,n]
  have hb : b = false := by
    cases e : b with
    | false => rfl
    | true => exact False.elim (no_both (saturated_consistent hG h) ⟨Or.inr ⟨n+1,e ▸ hm⟩,hf⟩)
  refine ⟨contextBound ((false,q)::l),Or.inr ⟨n+1,?_⟩⟩
  unfold stages
  simp only [n,enumP_encode]
  change (false,p.inst i (contextBound ((false,q)::l))) ∈ nameList (witnessList b q ((b,q)::l)) _
  rw [hb]
  simp [witnessList,nameList,q]

end NFUTopos.Deductive
