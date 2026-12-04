import NFUTopos.Specification
import NFUETCS
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Tauto

namespace NFUTopos.ETCSBridge
universe u
variable {U : Type u}
open NFUETCS (Val put)

def varName (t i : Nat) : Nat := 2 * Nat.pair t i

theorem varName_eq {t i s j : Nat} : varName t i = varName s j ↔ t = s ∧ i = j := by
  unfold varName
  constructor
  · intro h
    have he : Nat.pair t i = Nat.pair s j := by omega
    have hp := congrArg Nat.unpair he
    simpa only [Nat.unpair_pair, Prod.mk.injEq] using hp
  · rintro ⟨rfl,rfl⟩
    rfl

def termParams : {t : Nat} → NFUETCS.Term U t → List (Nat × U)
  | _, .var _ => []
  | t, .param a => [(t,a)]
  | _, .pair a b => termParams a ++ termParams b

def params : NFUETCS.Formula U → List (Nat × U)
  | .equal a b | .member a b => termParams a ++ termParams b
  | .seth a => termParams a
  | .bot => []
  | .conj p q | .disj p q | .impl p q | .bi p q => params p ++ params q
  | .neg p | .existsE _ _ p | .forallE _ _ p => params p

def eraseTerm (name : Nat × U → Nat) : {t : Nat} → NFUETCS.Term U t → Term
  | t, .var i => .var (varName t i)
  | t, .param a => .var (name (t,a))
  | _, .pair a b => .pair (eraseTerm name a) (eraseTerm name b)

def neg (p : Formula) : Formula := .imp p .bot
def conj (p q : Formula) : Formula := neg (.imp p (neg q))
def disj (p q : Formula) : Formula := .imp (neg p) q

@[simp] theorem eval_neg (N : Signature U) (w : Nat → U) (p : Formula) :
    (neg p).eval N w ↔ ¬ p.eval N w := Iff.rfl
@[simp] theorem eval_conj (N : Signature U) (w : Nat → U) (p q : Formula) :
    (conj p q).eval N w ↔ p.eval N w ∧ q.eval N w := by
  classical
  simp only [conj, eval_neg, Formula.eval]
  tauto
@[simp] theorem eval_disj (N : Signature U) (w : Nat → U) (p q : Formula) :
    (disj p q).eval N w ↔ p.eval N w ∨ q.eval N w := by
  classical
  simp only [disj, Formula.eval, eval_neg]
  tauto

def erase (name : Nat × U → Nat) : NFUETCS.Formula U → Formula
  | .equal a b => .eq (eraseTerm name a) (eraseTerm name b)
  | .member a b => .mem (eraseTerm name a) (eraseTerm name b)
  | .seth a => .isSet (eraseTerm name a)
  | .bot => .bot
  | .conj p q => conj (erase name p) (erase name q)
  | .disj p q => disj (erase name p) (erase name q)
  | .neg p => neg (erase name p)
  | .impl p q => .imp (erase name p) (erase name q)
  | .bi p q => conj (.imp (erase name p) (erase name q)) (.imp (erase name q) (erase name p))
  | .existsE t i p => neg (.all (varName t i) (neg (erase name p)))
  | .forallE t i p => .all (varName t i) (erase name p)

def lang (N : Signature U) : NFUETCS.Lang U := ⟨N.mem,N.isSet,N.pair⟩

theorem term_eval (N : Signature U) (name : Nat × U → Nat)
    (w : Nat → U) (v : Val U) (hv : ∀ t i, w (varName t i) = v t i)
    {t : Nat} (a : NFUETCS.Term U t)
    (hp : ∀ p ∈ termParams a, w (name p) = p.2) :
    (eraseTerm name a).eval N w = a.eval (lang N) v := by
  induction a with
  | var i => simpa [eraseTerm,Term.eval,NFUETCS.Term.eval] using hv t i
  | param x => simpa [eraseTerm,Term.eval,NFUETCS.Term.eval] using hp (t,x) (by simp [termParams])
  | pair a b ha hb =>
    simp only [termParams] at hp
    simp only [eraseTerm, Term.eval, NFUETCS.Term.eval, lang]
    rw [ha (fun p h => hp p (List.mem_append_left _ h)),
      hb (fun p h => hp p (List.mem_append_right _ h))]
    rfl

theorem eval_erase (N : Signature U) (name : Nat × U → Nat)
    (hf : ∀ p t i, name p ≠ varName t i) (p : NFUETCS.Formula U)
    (w : Nat → U) (v : Val U) (hv : ∀ t i, w (varName t i) = v t i)
    (hp : ∀ a ∈ params p, w (name a) = a.2) :
    (erase name p).eval N w ↔ p.eval (lang N) v := by
  classical
  induction p generalizing w v with
  | equal a b | member a b =>
    simp only [erase, Formula.eval, NFUETCS.Formula.eval, lang]
    rw [term_eval N name w v hv a (fun p h => hp p (List.mem_append_left _ h)),
      term_eval N name w v hv b (fun p h => hp p (List.mem_append_right _ h))]
    rfl
  | seth a => simp [erase, Formula.eval, NFUETCS.Formula.eval, lang, term_eval N name w v hv a hp]
  | bot => rfl
  | conj p q ha hb | disj p q ha hb | impl p q ha hb | bi p q ha hb =>
    have e₁ := ha w v hv (fun a h => hp a (List.mem_append_left _ h))
    have e₂ := hb w v hv (fun a h => hp a (List.mem_append_right _ h))
    simp [erase, Formula.eval, NFUETCS.Formula.eval, e₁, e₂, iff_iff_implies_and_implies]
  | neg p ih => simp [erase, NFUETCS.Formula.eval, ih w v hv hp]
  | existsE t i p ih | forallE t i p ih =>
    have he (x : U) := ih (update w (varName t i) x) (put v t i x)
      (fun s j => by simp [update, put, varName_eq, hv])
      (fun a ha => by simp [update, hf, hp a ha])
    first
    | simpa only [erase, eval_neg, Formula.eval, NFUETCS.Formula.eval, he, not_forall, not_not]
    | simp only [erase, Formula.eval, NFUETCS.Formula.eval, he]

theorem term_typed (name : Nat × U → Nat) (lev : Nat → Int)
    (hv : ∀ t i, lev (varName t i) = (t : Int))
    {t : Nat} (a : NFUETCS.Term U t) (hp : ∀ p ∈ termParams a, lev (name p) = (p.1 : Int)) :
    (eraseTerm name a).wellTyped lev ∧ (eraseTerm name a).level lev = (t : Int) := by
  induction a with
  | var i => simp [eraseTerm,Term.wellTyped,Term.level,hv]
  | param x => simpa [eraseTerm,Term.wellTyped,Term.level] using hp (t,x) (by simp [termParams])
  | pair a b ha hb =>
    simp only [termParams] at hp
    obtain ⟨ha, ea⟩ := ha (fun p h => hp p (List.mem_append_left _ h))
    obtain ⟨hb, eb⟩ := hb (fun p h => hp p (List.mem_append_right _ h))
    simpa only [eraseTerm, Term.wellTyped, Term.level] using And.intro (And.intro ha (And.intro hb (ea.trans eb.symm))) ea

theorem erase_typed (name : Nat × U → Nat) (lev : Nat → Int)
    (hv : ∀ t i, lev (varName t i) = (t : Int))
    (p : NFUETCS.Formula U) (hp : ∀ a ∈ params p, lev (name a) = (a.1 : Int)) :
    (erase name p).stratified lev := by
  induction p with
  | equal a b | member a b =>
    obtain ⟨ha,ea⟩ := term_typed name lev hv a (fun p h => hp p (List.mem_append_left _ h))
    obtain ⟨hb,eb⟩ := term_typed name lev hv b (fun p h => hp p (List.mem_append_right _ h))
    exact ⟨ha,hb,by rw [ea,eb] <;> simp⟩
  | seth a => exact (term_typed name lev hv a hp).1
  | bot => trivial
  | conj p q ha hb | disj p q ha hb | impl p q ha hb | bi p q ha hb =>
    have h₁ := ha (fun a h => hp a (List.mem_append_left _ h))
    have h₂ := hb (fun a h => hp a (List.mem_append_right _ h))
    simp [erase, conj, disj, neg, Formula.stratified, h₁, h₂]
  | neg p ih | existsE _ _ p ih | forallE _ _ p ih =>
    simp [erase, neg, Formula.stratified, ih hp]

theorem comprehension (N : Signature U) (h : Comprehension N) (t : Nat)
    (p : NFUETCS.Formula U) (v : Val U) :
    ∃ a, N.isSet a ∧ ∀ x, N.mem x a ↔ p.eval (lang N) (put v t 0 x) := by
  classical
  let ps := params p
  let name (a : Nat × U) := 2 * ps.idxOf a + 1
  let get (i : Nat) := (ps[i]?).getD (0,v 0 0)
  let w (i : Nat) := if i % 2 = 0 then v (Nat.unpair (i/2)).1 (Nat.unpair (i/2)).2 else (get (i/2)).2
  let lev (i : Nat) : Int := if i % 2 = 0 then (Nat.unpair (i/2)).1 else (get (i/2)).1
  have he (t i : Nat) : w (varName t i) = v t i := by
    have hmod : (2 * Nat.pair t i) % 2 = 0 := by omega
    have hdiv : (2 * Nat.pair t i) / 2 = Nat.pair t i := by omega
    simp [w,varName,hmod,hdiv,Nat.unpair_pair]
  have hl (t i : Nat) : lev (varName t i) = (t : Int) := by
    have hmod : (2 * Nat.pair t i) % 2 = 0 := by omega
    have hdiv : (2 * Nat.pair t i) / 2 = Nat.pair t i := by omega
    simp [lev,varName,hmod,hdiv,Nat.unpair_pair]
  have hget (a : Nat × U) (ha : a ∈ ps) : get (name a / 2) = a := by
    have hi := List.idxOf_lt_length_iff.mpr ha
    have hdiv : name a / 2 = ps.idxOf a := by dsimp [name]; omega
    simp [get,hdiv,List.getElem?_eq_getElem hi]
  have hn (a : Nat × U) (s j : Nat) : name a ≠ varName s j := by
    simp only [name,varName]
    omega
  have hw (a : Nat × U) (ha : a ∈ ps) : w (name a) = a.2 := by
    have hm : name a % 2 ≠ 0 := by dsimp [name]; omega
    simp [w,hm,hget a ha]
  have ht (a : Nat × U) (ha : a ∈ ps) : lev (name a) = (a.1 : Int) := by
    have hm : name a % 2 ≠ 0 := by dsimp [name]; omega
    simp [lev,hm,hget a ha]
  obtain ⟨a,ha,hm⟩ := h (erase name p) lev w (varName t 0) (erase_typed name lev hl p ht)
  refine ⟨a,ha,fun x => (hm x).trans (eval_erase N name hn p _ _ ?_ ?_)⟩
  · intro s j
    simp [update,put,varName_eq,he]
  · intro b hb
    simp [update,hn,hw b hb]

def theory {N : Expansion U} (h : N.Axioms) : NFUETCS.Theory U where
  L := lang N.toSignature
  inhabited := h.base.nonempty
  mem_set := h.base.sethood _ _
  ext := h.base.extensionality _ _
  pair_inj := h.base.pair_injective _ _ _ _
  comp := comprehension N.toSignature h.base.comprehension
  F := N.F
  empty_pair := h.base.empty_pair
  F1 := h.f1 _ _ _ _
  F2 := h.f2 _ _
  F3 := h.f3 _
  F4 := h.f4 _ _ _ _
  LF := by
    intro a ha hd
    obtain ⟨g,hg,he⟩ := h.lf a ⟨ha,hd⟩
    refine ⟨g,hg,fun x y => ⟨?_,?_⟩⟩
    · intro hp
      obtain ⟨a,b,ha,hb,hab⟩ := (he _).mp hp
      obtain ⟨rfl,rfl⟩ := h.base.pair_injective _ _ _ _ hab
      exact ⟨ha,hb⟩
    · exact fun ⟨hx,hy⟩ => (he _).mpr ⟨x,y,hx,hy,rfl⟩
  PR := by
    intro a ha hd
    obtain ⟨e,r,he,hr,hs,hu⟩ := h.pr a ⟨ha,hd⟩
    refine ⟨e,r,he.1,he.2,hr,?_,?_⟩
    · intro z hz
      obtain ⟨x,y,hx,hy,heq⟩ := hs z hz
      exact ⟨x,y,heq,hx,hy⟩
    · intro b hb hsub
      obtain ⟨x,hx,hrep,huniq⟩ := hu b ⟨hb,hsub⟩
      exact ⟨x,⟨hx,hrep⟩,fun y ⟨hy,hyrep⟩ => huniq y hy hyrep⟩

end NFUTopos.ETCSBridge
