import Holmes.ClassicalTactics
import Holmes.ZCRankLR

/-! The finite-rank-history arguments need internal Foundation and Separation,
    but not Replacement. Work with represented history graphs throughout. -/
namespace Holmes.ModelTheory
universe u

namespace RankHistoryLaws
variable {U : Type u} (M : Recovered U)

def Trans (a : U) : Prop := ∀ x y, M.E x y → M.E y a → M.E x a

def Ord (a : U) : Prop := Trans M a ∧
  (∀ x, M.E x a → Trans M x) ∧
  (∀ x y, M.E x a → M.E y a → x = y ∨ M.E x y ∨ M.E y x)

def Le (a b : U) : Prop := M.E a b ∨ a = b

def Limit (a : U) : Prop := (∃ x, M.E x a) ∧ ∀ x, M.E x a → ∃ y, M.E y a ∧ M.E x y

def Inductive (a : U) : Prop := M.E M.empty a ∧ ∀ x, M.E x a →
  ∃ y, M.E y a ∧ ∀ z, M.E z y ↔ M.E z x ∨ z = x

structure History (l h : U) : Prop where
  entries : ∀ z, M.E z h → ∃ i a, Le M i l ∧ z = M.pair i a
  total : ∀ i, Le M i l → ∃ a, M.Edge h i a ∧ ∀ b, M.Edge h i b → b = a
  recur : ∀ i a, M.Edge h i a → ∀ x, M.E x a ↔
    ∃ k b, M.E k i ∧ M.Edge h k b ∧ M.Sub x b

def RankWitness (r : U) : Prop := ∃ l h, Ord M l ∧ Limit M l ∧
  (∃ w, M.E w l ∧ Inductive M w) ∧ History M l h ∧ M.Edge h l r

/-- A pair of ordinal sets has no incomparable elements outside each other.
    The differences are obtained by Separation, not by a collection axiom. -/
theorem difference_min (foundation : InternalFoundation M) (a b : U)
    (nonempty : ∃ x, M.E x a ∧ ¬ M.E x b) :
    ∃ x, M.E x a ∧ ¬ M.E x b ∧ ∀ y, M.E y a → ¬ M.E y b → ¬ M.E y x := by
  let φ : Formula U := .not (.mem (v 0) (k b))
  obtain ⟨d,hd⟩ := M.separate a φ (fun x => ¬ M.E x b) (by intro ρ; rfl)
  obtain ⟨x,hx,hmin⟩ := foundation d (by
    obtain ⟨x,hxa,hxb⟩ := nonempty
    exact ⟨x,(hd x).2 ⟨hxa,hxb⟩⟩)
  have hx' := (hd x).1 hx
  exact ⟨x,hx'.1,hx'.2,fun y hya hyb => hmin y ((hd y).2 ⟨hya,hyb⟩)⟩

theorem ord_subset_or_subset (foundation : InternalFoundation M) {a b : U}
    (ha : Ord M a) (hb : Ord M b) : M.Sub a b ∨ M.Sub b a := by
  classical
  by_cases hab : M.Sub a b
  · exact Or.inl hab
  by_cases hba : M.Sub b a
  · exact Or.inr hba
  exfalso
  have exab : ∃ x, M.E x a ∧ ¬ M.E x b := by
    by_contra hn
    apply hab
    intro x hx
    by_contra hy
    exact hn ⟨x,hx,hy⟩
  have exba : ∃ x, M.E x b ∧ ¬ M.E x a := by
    by_contra hn
    apply hba
    intro x hx
    by_contra hy
    exact hn ⟨x,hx,hy⟩
  obtain ⟨x,hxa,hxb,hxmin⟩ := difference_min M foundation a b exab
  obtain ⟨y,hyb,hya,hymin⟩ := difference_min M foundation b a exba
  have xy : M.Sub x y := by
    intro z hzx
    have hza := ha.1 z x hzx hxa
    have hzb : M.E z b := by
      by_contra h
      exact hxmin z hza h hzx
    rcases hb.2.2 z y hzb hyb with he | hz | hz
    · exact False.elim (hya (he ▸ hza))
    · exact hz
    · exact False.elim (hya (ha.1 y z hz hza))
  have yx : M.Sub y x := by
    intro z hzy
    have hzb := hb.1 z y hzy hyb
    have hza : M.E z a := by
      by_contra h
      exact hymin z hzb h hzy
    rcases ha.2.2 z x hza hxa with he | hz | hz
    · exact False.elim (hxb (he ▸ hzb))
    · exact hz
    · exact False.elim (hxb (hb.1 x z hz hzb))
  have he : x = y := M.ext (fun z => ⟨xy z,yx z⟩)
  exact hya (he ▸ hxa)

theorem ord_proper_subset_mem (foundation : InternalFoundation M) {a b : U}
    (ha : Ord M a) (hb : Ord M b) (sub : M.Sub a b) (ne : a ≠ b) : M.E a b := by
  classical
  have ex : ∃ x, M.E x b ∧ ¬ M.E x a := by
    by_contra hn
    apply ne
    apply M.ext
    intro x
    exact ⟨sub x,fun hx => by by_contra hy; exact hn ⟨x,hx,hy⟩⟩
  obtain ⟨x,hxb,hxa,hmin⟩ := difference_min M foundation b a ex
  have eq : a = x := M.ext (fun z => by
    constructor
    · intro hza
      rcases hb.2.2 z x (sub z hza) hxb with he | hz | hz
      · exact False.elim (hxa (he ▸ hza))
      · exact hz
      · exact False.elim (hxa (ha.1 x z hz hza))
    · intro hzx
      have hzb := hb.1 z x hzx hxb
      by_contra hza
      exact hmin z hzb hza hzx)
  simpa [eq] using hxb

theorem ord_linear (foundation : InternalFoundation M) {a b : U} (ha : Ord M a) (hb : Ord M b) :
    a = b ∨ M.E a b ∨ M.E b a := by
  classical
  by_cases eq : a = b
  · exact Or.inl eq
  rcases ord_subset_or_subset M foundation ha hb with hs | hs
  · exact Or.inr (Or.inl (ord_proper_subset_mem M foundation ha hb hs eq))
  · exact Or.inr (Or.inr (ord_proper_subset_mem M foundation hb ha hs (Ne.symm eq)))

theorem le_down {l i k : U} (hl : Ord M l) (hi : Le M i l) (hk : M.E k i) : Le M k l := by
  rcases hi with hi | rfl
  · exact Or.inl (hl.1 _ _ hk hi)
  · exact Or.inl hk

theorem edge_value {l h i a : U} (hist : History M l h) (edge : M.Edge h i a) : Le M i l := by
  obtain ⟨j,b,hj,he⟩ := hist.entries _ edge
  have eq := M.pair_inj he
  exact eq.1.symm ▸ hj

theorem stage_sub {l h i j a b : U} (hl : Ord M l) (hist : History M l h)
    (hi : M.Edge h i a) (hj : M.Edge h j b) (hij : M.E i j) : M.Sub a b := by
  have ht : Trans M j := by
    rcases edge_value M hist hj with hj' | rfl
    · exact hl.2.1 j hj'
    · exact hl.1
  intro x hx
  obtain ⟨k,c,hki,hkc,hsub⟩ := (hist.recur _ _ hi x).1 hx
  exact (hist.recur _ _ hj x).2 ⟨k,c,ht _ _ hki hij,hkc,hsub⟩

theorem stage_trans {l h i a : U} (hl : Ord M l) (hist : History M l h) (hi : M.Edge h i a) : Trans M a := by
  intro x y hxy hya
  obtain ⟨k,b,hki,hkb,hs⟩ := (hist.recur _ _ hi y).1 hya
  exact stage_sub M hl hist hkb hi hki x (hs x hxy)

/-- Histories agree on a common initial segment. The set of bad indices
    is a separated subset of l+1, and Foundation supplies a first bad index. -/
theorem histories_agree (foundation : InternalFoundation M) {l m h g : U}
    (hl : Ord M l) (hm : Ord M m) (hist : History M l h) (hist' : History M m g)
    (bound : Le M l m) : ∀ i, Le M i l → ∀ a b, M.Edge h i a → M.Edge g i b → a = b := by
  classical
  let domain := M.union (M.upair l (M.single l))
  have dom (i : U) : M.E i domain ↔ Le M i l := by
    constructor
    · intro hx
      obtain ⟨z,hz,hiz⟩ := (M.mem_union _ _).1 hx
      rcases (M.mem_upair _ _ _).1 hz with rfl | rfl
      · exact Or.inl hiz
      · exact Or.inr ((M.mem_single _ _).1 hiz)
    · intro hx
      rcases hx with hx | eq
      · exact (M.mem_union _ _).2 ⟨l,(M.mem_upair _ _ _).2 (Or.inl rfl),hx⟩
      · subst i
        exact (M.mem_union _ _).2 ⟨M.single l,(M.mem_upair _ _ _).2 (Or.inr rfl),(M.mem_single _ _).2 rfl⟩
  let φ : Formula U := .ex 1 (.ex 2 (.and (.mem (.pair (v 0) (v 1)) (k h))
    (.and (.mem (.pair (v 0) (v 2)) (k g)) (.not (.eq (v 1) (v 2))))))
  let P (i : U) := ∃ a b, M.Edge h i a ∧ M.Edge g i b ∧ a ≠ b
  obtain ⟨bad,hbad⟩ := M.separate domain φ P (by
    intro ρ; simp [φ,P,Recovered.Edge,Formula.eval,Term.eval,put])
  intro i hi a b ha hb
  by_contra ne
  have hnon : ∃ j, M.E j bad := ⟨i,(hbad i).2 ⟨(dom i).2 hi,a,b,ha,hb,ne⟩⟩
  obtain ⟨j,hj,hmin⟩ := foundation bad hnon
  obtain ⟨hjdom,c,d,hc,hd,hne⟩ := (hbad j).1 hj
  apply hne
  apply M.ext
  intro x
  have earlier (k : U) (hkj : M.E k j) : Le M k l ∧ Le M k m := by
    have hkl := le_down M hl ((dom j).1 hjdom) hkj
    refine ⟨hkl,?_⟩
    rcases bound with hlt | rfl
    · rcases hkl with hkl | rfl
      · exact Or.inl (hm.1 _ _ hkl hlt)
      · exact Or.inl hlt
    · exact hkl
  constructor
  · intro hx
    obtain ⟨k,u,hkj,hu,hsub⟩ := (hist.recur _ _ hc x).1 hx
    obtain ⟨kl,km⟩ := earlier k hkj
    obtain ⟨w,hw,_⟩ := hist'.total k km
    have eq : u = w := by
      by_contra hn
      exact hmin k ((hbad k).2 ⟨(dom k).2 kl,u,w,hu,hw,hn⟩) hkj
    exact (hist'.recur _ _ hd x).2 ⟨k,w,hkj,hw,eq ▸ hsub⟩
  · intro hx
    obtain ⟨k,u,hkj,hu,hsub⟩ := (hist'.recur _ _ hd x).1 hx
    obtain ⟨kl,_⟩ := earlier k hkj
    obtain ⟨w,hw,_⟩ := hist.total k kl
    have eq : w = u := by
      by_contra hn
      exact hmin k ((hbad k).2 ⟨(dom k).2 kl,w,u,hw,hu,hn⟩) hkj
    exact (hist.recur _ _ hc x).2 ⟨k,w,hkj,hw,eq.symm ▸ hsub⟩

/-- Actual rank sets are linearly membership ordered. -/
theorem rank_linear (foundation : InternalFoundation M) {r s : U}
    (hr : RankWitness M r) (hs : RankWitness M s) : r = s ∨ M.E r s ∨ M.E s r := by
  obtain ⟨l,h,hl,_,_,hist,he⟩ := hr
  obtain ⟨m,g,hm,_,_,hist',he'⟩ := hs
  rcases ord_linear M foundation hl hm with eq | lt | lt
  · subst m
    exact Or.inl (histories_agree M foundation hl hl hist hist' (Or.inr rfl) l (Or.inr rfl) r s he he')
  · obtain ⟨a,ha,_⟩ := hist'.total l (Or.inl lt)
    have eq := histories_agree M foundation hl hm hist hist' (Or.inl lt) l (Or.inr rfl) r a he ha
    exact Or.inr (Or.inl ((hist'.recur _ _ he' r).2 ⟨l,a,lt,ha,fun x hx => eq ▸ hx⟩))
  · obtain ⟨a,ha,_⟩ := hist.total m (Or.inl lt)
    have eq := histories_agree M foundation hm hl hist' hist (Or.inl lt) m (Or.inr rfl) s a he' ha
    exact Or.inr (Or.inr ((hist.recur _ _ he s).2 ⟨m,a,lt,ha,fun x hx => eq ▸ hx⟩))

/-- Every actual limit rank has the closure laws required by Boffa. -/
theorem rank_closed (foundation : InternalFoundation M) {r : U} (hr : RankWitness M r) : ClosedRank M r := by
  obtain ⟨l,h,hl,hlim,_,hist,he⟩ := hr
  have tr := stage_trans M hl hist he
  have bound (x : U) (hx : M.E x r) := (hist.recur _ _ he x).1 hx
  have self : ¬ M.E r r := by
    intro hs
    obtain ⟨x,hx,hmin⟩ := foundation (M.single r) ⟨r,(M.mem_single _ _).2 rfl⟩
    have eq := (M.mem_single _ _).1 hx
    subst x
    exact hmin r ((M.mem_single _ _).2 rfl) hs
  refine ⟨tr,?_,?_,?_,?_,?_,self⟩
  · obtain ⟨i,hi⟩ := hlim.1
    obtain ⟨a,ha,_⟩ := hist.total i (Or.inl hi)
    exact (hist.recur _ _ he _).2 ⟨i,a,hi,ha,fun x hx => False.elim (M.mem_empty x hx)⟩
  · intro x y hx hy
    obtain ⟨i,a,hi,ha,hsub⟩ := bound x hx
    obtain ⟨j,b,hj,hb,hsub'⟩ := bound y hy
    -- A single later stage contains both x and y.
    have later : ∃ t, M.E t l ∧ M.E i t ∧ M.E j t := by
      rcases hl.2.2 i j hi hj with eq | lt | lt
      · subst j
        obtain ⟨t,ht,hit⟩ := hlim.2 i hi
        exact ⟨t,ht,hit,hit⟩
      · obtain ⟨t,ht,hjt⟩ := hlim.2 j hj
        exact ⟨t,ht,hl.2.1 t ht i j lt hjt,hjt⟩
      · obtain ⟨t,ht,hit⟩ := hlim.2 i hi
        exact ⟨t,ht,hit,hl.2.1 t ht j i lt hit⟩
    obtain ⟨t,ht,hit,hjt⟩ := later
    obtain ⟨c,hc,_⟩ := hist.total t (Or.inl ht)
    have xc := (hist.recur _ _ hc x).2 ⟨i,a,hit,ha,hsub⟩
    have yc := (hist.recur _ _ hc y).2 ⟨j,b,hjt,hb,hsub'⟩
    exact (hist.recur _ _ he _).2 ⟨t,c,ht,hc,fun z hz => by
      rcases (M.mem_upair _ _ _).1 hz with rfl | rfl
      · exact xc
      · exact yc⟩
  · intro x hx
    obtain ⟨i,a,hi,ha,hs⟩ := bound x hx
    refine (hist.recur _ _ he _).2 ⟨i,a,hi,ha,?_⟩
    intro z hz
    obtain ⟨y,hy,hzy⟩ := (M.mem_union _ _).1 hz
    exact stage_trans M hl hist ha z y hzy (hs y hy)
  · intro x hx
    obtain ⟨i,a,hi,ha,hs⟩ := bound x hx
    obtain ⟨t,ht,hit⟩ := hlim.2 i hi
    obtain ⟨b,hb,_⟩ := hist.total t (Or.inl ht)
    refine (hist.recur _ _ he _).2 ⟨t,b,ht,hb,?_⟩
    intro y hy
    exact (hist.recur _ _ hb y).2 ⟨i,a,hit,ha,fun z hz => hs z ((M.mem_power _ _).1 hy z hz)⟩
  · intro a b ha hs
    obtain ⟨i,c,hi,hc,hsub⟩ := bound a ha
    exact (hist.recur _ _ he _).2 ⟨i,c,hi,hc,fun x hx => hsub x (hs x hx)⟩

/-- Each ordinal index is a subset of its own rank. A bad-index set inside
    l+1 is represented by Separation; its least member contradicts recurrence. -/
theorem index_sub_stage (foundation : InternalFoundation M) {l h : U}
    (hl : Ord M l) (hist : History M l h) :
    ∀ i a, Le M i l → M.Edge h i a → M.Sub i a := by
  classical
  let domain := M.union (M.upair l (M.single l))
  have dom (i : U) : M.E i domain ↔ Le M i l := by
    constructor
    · intro hx
      obtain ⟨z,hz,hiz⟩ := (M.mem_union _ _).1 hx
      rcases (M.mem_upair _ _ _).1 hz with rfl | rfl
      · exact Or.inl hiz
      · exact Or.inr ((M.mem_single _ _).1 hiz)
    · intro hx
      rcases hx with hx | eq
      · exact (M.mem_union _ _).2 ⟨l,(M.mem_upair _ _ _).2 (Or.inl rfl),hx⟩
      · subst i
        exact (M.mem_union _ _).2 ⟨M.single l,(M.mem_upair _ _ _).2 (Or.inr rfl),(M.mem_single _ _).2 rfl⟩
  let φ : Formula U := .ex 1 (.and (.mem (.pair (v 0) (v 1)) (k h))
    (.ex 2 (.and (.mem (v 2) (v 0)) (.not (.mem (v 2) (v 1))))))
  let P (i : U) := ∃ a, M.Edge h i a ∧ ∃ k, M.E k i ∧ ¬ M.E k a
  obtain ⟨bad,hbad⟩ := M.separate domain φ P (by
    intro ρ; simp [φ,P,Recovered.Edge,Formula.eval,Term.eval,put])
  intro i a hi ha k hk
  by_contra hka
  obtain ⟨j,hj,hmin⟩ := foundation bad ⟨i,(hbad i).2 ⟨(dom i).2 hi,a,ha,k,hk,hka⟩⟩
  obtain ⟨hjd,b,hb,t,ht,htb⟩ := (hbad j).1 hj
  have htl := le_down M hl ((dom j).1 hjd) ht
  obtain ⟨c,hc,_⟩ := hist.total t htl
  have hs : M.Sub t c := by
    intro z hz
    by_contra hn
    exact hmin t ((hbad t).2 ⟨(dom t).2 htl,c,hc,z,hz,hn⟩) ht
  exact htb ((hist.recur _ _ hb t).2 ⟨t,c,ht,hc,hs⟩)

theorem rank_infinity (foundation : InternalFoundation M) {r : U} (hr : RankWitness M r) : InductiveIn M r := by
  obtain ⟨l,h,hl,_,⟨w,hw,hi⟩,hist,he⟩ := hr
  obtain ⟨a,ha,_⟩ := hist.total w (Or.inl hw)
  have sub := index_sub_stage M foundation hl hist w a (Or.inl hw) ha
  exact ⟨w,(hist.recur _ _ he w).2 ⟨w,a,hw,ha,sub⟩,hi.1,hi.2⟩

end RankHistoryLaws
end Holmes.ModelTheory
