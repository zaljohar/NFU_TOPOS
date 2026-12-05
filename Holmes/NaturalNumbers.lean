import Holmes.Category

namespace Holmes.Recovered

universe u
variable {U : Type u} (M : Recovered U)

/-- Induction is over represented subsets of the model's number set. -/
structure InternalPeano (n zero : U) (s : M.Hom n n) : Prop where
  zero_mem : M.E zero n
  zero_not_succ : ∀ x, ¬ M.Edge s.code x zero
  succ_inj : ∀ x y z, M.Edge s.code x z → M.Edge s.code y z → x = y
  induction : ∀ i, M.E zero i →
    (∀ x y, M.E x i → M.Edge s.code x y → M.E y i) →
    ∀ x, M.E x n → M.E x i

/-- Recursion with point-valued zero, equivalent to the categorical form
    with a terminal-source zero arrow. -/
def Recursion {n : U} (zero : U) (s : M.Hom n n) : Prop :=
  ∀ a b, M.E b a → ∀ f : M.Hom a a, ∃ g : M.Hom n a,
    M.Edge g.code zero b ∧ M.comp s g = M.comp g f ∧
    ∀ h : M.Hom n a, M.Edge h.code zero b →
      M.comp s h = M.comp h f → h = g

theorem internal_recursion {n zero : U} {s : M.Hom n n}
    (pn : M.InternalPeano n zero s) : M.Recursion zero s := by
  intro a b hb f
  let Closed (r : U) : Prop := M.Edge r zero b ∧
    ∀ x y x' y', M.Edge r x y → M.Edge s.code x x' → M.Edge f.code y y' →
      M.Edge r x' y'
  let predicate : Formula U :=
    .all 3 (.imp (.and (.mem (v 3) (k (M.power (M.prod n a))))
      (.and (.mem (pairT (k zero) (k b)) (v 3))
        (.all 4 (.all 5 (.all 6 (.all 7 (.imp
          (.and (.mem (pairT (v 4) (v 5)) (v 3))
            (.and (edgeF s.code (v 4) (v 6)) (edgeF f.code (v 5) (v 7))))
          (.mem (pairT (v 6) (v 7)) (v 3)))))))))
      (.mem (pairT (v 1) (v 2)) (v 3)))
  obtain ⟨r,hr⟩ := M.graph n a predicate (fun x y =>
    ∀ q, M.E q (M.power (M.prod n a)) → Closed q → M.Edge q x y) (by
      intro ρ
      simp [predicate,Formula.eval,Term.eval,put,Closed,Edge,and_imp])
  have least {q : U} (hq : M.E q (M.power (M.prod n a))) (hc : Closed q) :
      ∀ x y, M.Edge r x y → M.Edge q x y :=
    fun x y h => ((M.edge_spec hr x y).1 h).2.2 q hq hc
  have rc : Closed r := by
    refine ⟨(M.edge_spec hr zero b).2 ⟨pn.zero_mem,hb,fun q _ h => h.1⟩,?_⟩
    intro x y x' y' h hs hf
    exact (M.edge_spec hr x' y').2 ⟨(M.bounds s.valid hs).2,
      (M.bounds f.valid hf).2,fun q hq hc => hc.2 x y x' y' (least hq hc x y h) hs hf⟩
  let step : Formula U := .or (.and (.eq (v 1) (k zero)) (.eq (v 2) (k b)))
    (.ex 3 (.ex 4 (.and (edgeF r (v 3) (v 4))
      (.and (edgeF s.code (v 3) (v 1)) (edgeF f.code (v 4) (v 2))))))
  obtain ⟨t,ht⟩ := M.graph n a step (fun x y => (x = zero ∧ y = b) ∨
    ∃ w z, M.Edge r w z ∧ M.Edge s.code w x ∧ M.Edge f.code z y) (by
      intro ρ
      simp [step,Formula.eval,Term.eval,put,Edge])
  have tr (x y : U) (h : M.Edge t x y) : M.Edge r x y := by
    rcases ((M.edge_spec ht x y).1 h).2.2 with ⟨rfl,rfl⟩ | ⟨w,z,hw,hs,hf⟩
    · exact rc.1
    · exact rc.2 w z x y hw hs hf
  have tc : Closed t := by
    refine ⟨(M.edge_spec ht zero b).2 ⟨pn.zero_mem,hb,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    intro x y x' y' h hs hf
    exact (M.edge_spec ht x' y').2 ⟨(M.bounds s.valid hs).2,
      (M.bounds f.valid hf).2,Or.inr ⟨x,y,tr x y h,hs,hf⟩⟩
  have invert {x y : U} (h : M.Edge r x y) : (x = zero ∧ y = b) ∨
      ∃ w z, M.Edge r w z ∧ M.Edge s.code w x ∧ M.Edge f.code z y := by
    have htp : M.E t (M.power (M.prod n a)) := (M.mem_power _ _).2 (by
      intro z hz
      obtain ⟨x,y,rfl,hx,hy,_⟩ := (ht z).1 hz
      exact (M.mem_prod _ _ _ _).2 ⟨hx,hy⟩)
    exact ((M.edge_spec ht x y).1 (least htp tc x y h)).2.2
  let good : Formula U := .ex 1 (.and (edgeF r (v 0) (v 1))
    (.all 2 (.imp (edgeF r (v 0) (v 2)) (.eq (v 2) (v 1)))))
  obtain ⟨i,hi⟩ := M.separate n good (fun x => ∃ y, M.Edge r x y ∧
      ∀ z, M.Edge r x z → z = y) (by
        intro ρ
        simp [good,Formula.eval,Term.eval,put,Edge])
  have ih := pn.induction i ((hi zero).2 ⟨pn.zero_mem,b,rc.1,by
    intro z hz
    rcases invert hz with ⟨_,he⟩ | ⟨w,_,_,hs,_⟩
    · exact he
    · exact (pn.zero_not_succ w hs).elim⟩) (by
      intro x x' hx hs
      obtain ⟨_,y,hy,hu⟩ := (hi x).1 hx
      obtain ⟨y',_,hf⟩ := f.valid.total y ((M.edge_spec hr x y).1 hy).2.1
      refine (hi x').2 ⟨(M.bounds s.valid hs).2,y',rc.2 x y x' y' hy hs hf,?_⟩
      intro z hz
      rcases invert hz with ⟨he,_⟩ | ⟨w,v,hw,hs',hf'⟩
      · subst x'; exact (pn.zero_not_succ x hs).elim
      · have he := pn.succ_inj w x x' hs' hs
        subst w
        have he' := hu v hw
        subst v
        exact f.valid.single y z y' hf' hf)
  let g : M.Hom n a := ⟨r,⟨by
    intro z hz
    obtain ⟨x,y,he,hx,hy,_⟩ := (hr z).1 hz
    exact ⟨x,y,he,hx,hy⟩,by
    intro x hx
    obtain ⟨_,y,hy,_⟩ := (hi x).1 (ih x hx)
    exact ⟨y,((M.edge_spec hr x y).1 hy).2.1,hy⟩,by
    intro x y z hy hz
    obtain ⟨_,w,_,hw⟩ := (hi x).1 (ih x ((M.edge_spec hr x y).1 hy).1)
    exact (hw y hy).trans (hw z hz).symm⟩⟩
  refine ⟨g,rc.1,?_,?_⟩
  · apply Hom.ext
    intro x z
    simp only [M.comp_edge]
    constructor
    · rintro ⟨w,hs,hg⟩
      obtain ⟨y,hy,hxy⟩ := g.valid.total x (M.bounds s.valid hs).1
      obtain ⟨y',_,hf⟩ := f.valid.total y hy
      have he := g.valid.single w z y' hg (rc.2 x y w y' hxy hs hf)
      exact ⟨y,hxy,he.symm ▸ hf⟩
    · rintro ⟨y,hg,hf⟩
      obtain ⟨w,_,hs⟩ := s.valid.total x (M.bounds g.valid hg).1
      exact ⟨w,hs,rc.2 x y w z hg hs hf⟩
  · intro h hzero hcomp
    have hc : Closed h.code := ⟨hzero,by
      intro x y x' y' hxy hxx' hyy'
      have he := (M.comp_edge h f x y').2 ⟨y,hxy,hyy'⟩
      rw [← hcomp] at he
      obtain ⟨w,hs,hw⟩ := (M.comp_edge s h x y').1 he
      have ew := s.valid.single x w x' hs hxx'
      exact ew ▸ hw⟩
    have hp : M.E h.code (M.power (M.prod n a)) := (M.mem_power _ _).2 (by
      intro z hz
      obtain ⟨x,y,rfl,hx,hy⟩ := h.valid.clean z hz
      exact (M.mem_prod _ _ _ _).2 ⟨hx,hy⟩)
    apply Hom.ext
    intro x y
    refine ⟨fun hh => ?_,least hp hc x y⟩
    obtain ⟨w,_,hw⟩ := g.valid.total x (M.bounds h.valid hh).1
    have eq := h.valid.single x w y (least hp hc x w hw) hh
    exact eq ▸ hw

/-- A Dedekind-infinite set contains a represented Peano system, formed by
    intersecting the represented successor-closed subsets containing zero. -/
theorem peano_of_dedekind {a zero : U} (f : M.Hom a a) (hz : M.E zero a)
    (miss : ∀ x, ¬ M.Edge f.code x zero)
    (injective : ∀ x y z, M.Edge f.code x z → M.Edge f.code y z → x = y) :
    ∃ n, (∀ x, M.E x n → M.E x a) ∧ ∃ s : M.Hom n n, M.InternalPeano n zero s := by
  let Closed (i : U) : Prop := M.E zero i ∧
    ∀ x y, M.E x i → M.Edge f.code x y → M.E y i
  let φ : Formula U :=
    .all 1 (.imp (.and (.mem (v 1) (k (M.power a)))
      (.and (.mem (k zero) (v 1))
        (.all 2 (.all 3 (.imp (.and (.mem (v 2) (v 1)) (edgeF f.code (v 2) (v 3)))
          (.mem (v 3) (v 1)))))))
      (.mem (v 0) (v 1)))
  obtain ⟨n,hn⟩ := M.separate a φ
    (fun x => ∀ i, M.E i (M.power a) → Closed i → M.E x i) (by
      intro ρ
      simp [φ,Formula.eval,Term.eval,put,Closed,Edge,and_imp])
  have nclosed : Closed n := by
    refine ⟨(hn zero).2 ⟨hz,fun _ _ hc => hc.1⟩,?_⟩
    intro x y hx he
    exact (hn y).2 ⟨(M.bounds f.valid he).2,
      fun i hi hc => hc.2 x y ((hn x).1 hx |>.2 i hi hc) he⟩
  obtain ⟨r,hr⟩ := M.graph n n (edgeF f.code (v 1) (v 2)) (M.Edge f.code)
    (by intro ρ; rfl)
  let s : M.Hom n n := ⟨r,M.map_of_spec hr (by
    intro x hx
    obtain ⟨y,_,he⟩ := f.valid.total x ((hn x).1 hx).1
    exact ⟨y,nclosed.2 x y hx he,he⟩) (by
    intro x y z _ _ _
    exact f.valid.single x y z)⟩
  refine ⟨n,fun x hx => ((hn x).1 hx).1,s,nclosed.1,?_,?_,?_⟩
  · exact fun x h => miss x (((M.edge_spec hr x zero).1 h).2.2)
  · intro x y z hx hy
    exact injective x y z ((M.edge_spec hr x z).1 hx).2.2 ((M.edge_spec hr y z).1 hy).2.2
  · intro i hzero hstep x hx
    obtain ⟨w,hw⟩ := M.separate n (.mem (v 0) (k i)) (fun x => M.E x i)
      (by intro ρ; rfl)
    have hwp : M.E w (M.power a) :=
      (M.mem_power _ _).2 (fun z hz' => ((hn z).1 ((hw z).1 hz').1).1)
    have hwc : Closed w := by
      refine ⟨(hw zero).2 ⟨nclosed.1,hzero⟩,?_⟩
      intro y z hy he
      obtain ⟨hyn,hyi⟩ := (hw y).1 hy
      have hzn := nclosed.2 y z hyn he
      exact (hw z).2 ⟨hzn,hstep y z hyi ((M.edge_spec hr y z).2 ⟨hyn,hzn,he⟩)⟩
    exact ((hw x).1 (((hn x).1 hx).2 w hwp hwc)).2

end Holmes.Recovered
