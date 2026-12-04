import NFUTopos.ZFCConcrete

namespace NFUTopos
namespace ZFCConcrete
open ZFNatural ZFFiniteRecursion ZFPowerStages Data
universe u
variable {W : Type u} {m : W → W → Prop}

/-- A coherent family of automorphisms; the concrete instance below uses
    the integer shifts of the very same elementary Skolem hull. -/
structure ShiftFrame (d : Data m) where
  move : Int → W → W
  zero : ∀ x, move 0 x = x
  comp : ∀ k l x, move l (move k x) = move (k+l) x
  mem : ∀ k x y, m (move k x) (move k y) ↔ m x y
  one : ∀ x, move (-1) x = d.j.toFun x

namespace ShiftFrame
variable {d : Data m} (s : ShiftFrame d)

theorem inverse (k : Int) (x : W) : s.move (-k) (s.move k x) = x := by
  rw [s.comp,show k + -k = 0 by omega,s.zero]

theorem inj (k : Int) : Function.Injective (s.move k) := by
  intro x y h
  have hh := congrArg (s.move (-k)) h
  simpa only [s.inverse] using hh

theorem onto (k : Int) : Function.Surjective (s.move k) := by
  intro x
  refine ⟨s.move (-k) x,?_⟩
  rw [s.comp,show -k+k=0 by omega,s.zero]

theorem move_upair (k : Int) (a b : W) :
    s.move k (upair d.zfc a b) = upair d.zfc (s.move k a) (s.move k b) := by
  apply upair_unique d.zfc _ (upair_spec d.zfc _ _)
  intro x
  obtain ⟨y,rfl⟩ := s.onto k x
  rw [s.mem,upair_spec d.zfc a b y]
  constructor
  · intro h; exact h.elim (fun e => Or.inl (congrArg (s.move k) e)) (fun e => Or.inr (congrArg (s.move k) e))
  · intro h; exact h.elim (fun e => Or.inl (s.inj k e)) (fun e => Or.inr (s.inj k e))

theorem move_opair (k : Int) (a b : W) :
    s.move k (opair d.zfc a b) = opair d.zfc (s.move k a) (s.move k b) := by
  simp only [opair,s.move_upair]

noncomputable def ambient : AmbientSignature W where
  mem := m
  carrier k x := m x (s.move k d.U)
  setAt k x := m x (s.move k d.S)
  pairAt k x y := opair d.zfc (s.move k d.V) (opair d.zfc x y)

def enc (k : Int) (x : d.El) : W := s.move k x.val

theorem enc_inj (k : Int) (a b : d.El) : s.enc k a = s.enc k b → a = b :=
  fun h => Subtype.ext (s.inj k h)

theorem in_carrier (k : Int) (x : d.El) : s.ambient.carrier k (s.enc k x) :=
  (s.mem k x.val d.U).mpr x.property

theorem onto_carrier (k : Int) (z : W) (hz : s.ambient.carrier k z) : ∃ x : d.El, s.enc k x = z := by
  obtain ⟨x,rfl⟩ := s.onto k z
  exact ⟨⟨x,(s.mem k x d.U).mp hz⟩,rfl⟩

theorem pair_law (k : Int) (a b : d.El) :
    s.ambient.pairAt k (s.enc k a) (s.enc k b) = s.enc k (d.signature.pair a b) := by
  change opair d.zfc (s.move k d.V) (opair d.zfc (s.move k a.val) (s.move k b.val)) =
    s.move k (opair d.zfc d.V (opair d.zfc a.val b.val))
  rw [s.move_opair,s.move_opair]

theorem set_law (k : Int) (a : d.El) : d.signature.isSet a ↔ s.ambient.setAt k (s.enc k a) :=
  (s.mem k a.val d.S).symm

theorem mem_law (k : Int) (a b : d.El) : d.signature.mem a b ↔
    s.ambient.mem (s.enc k a) (s.enc (k+1) b) ∧ s.ambient.setAt (k+1) (s.enc (k+1) b) := by
  have he : s.move (k+1) (d.j.toFun a.val) = s.move k a.val := by
    rw [← s.one,s.comp,show (-1:Int)+(k+1)=k by omega]
  change (m b.val d.S ∧ m (d.j.toFun a.val) b.val) ↔
    m (s.move k a.val) (s.move (k+1) b.val) ∧ m (s.move (k+1) b.val) (s.move (k+1) d.S)
  rw [← he,s.mem,s.mem]
  exact and_comm

/-- Transfer of an internally defined subset of the shifted carrier back
    to U is an internal subset, because the automorphism acts on the
    representing set itself. This is not an assertion that the graph of
    the external automorphism is internal. -/
theorem pullback_internal (k : Int) (p : ZFFormula) (v : Nat → W) (i : Nat) :
    d.cut.internal (fun x => p.eval m (update v i (s.enc k x))) := by
  obtain ⟨b,hb⟩ := d.zfc.separation p v i (s.move k d.U)
  refine ⟨s.move (-k) b,?_⟩
  intro x
  have he : m x (s.move (-k) b) ↔ m (s.move k x) b := by
    rw [← s.mem k x (s.move (-k) b),s.comp,show -k+k=0 by omega,s.zero]
  rw [he,hb,s.mem]
  constructor
  · rintro ⟨hx,hp⟩; exact ⟨⟨x,hx⟩,rfl,hp⟩
  · rintro ⟨z,rfl,hz⟩; exact ⟨z.property,hz⟩

end ShiftFrame

/-- Same hull, same parameters, and the entire coherent integer action.
    The factor two corresponds to choosing j to shift down two positions. -/
theorem exists_shift_frame (h : HasZFCModel) :
    ∃ W : Type, ∃ m : W → W → Prop, ∃ d : Data m, Nonempty (ShiftFrame d) := by
  obtain ⟨W,M,hZ,hS,hF,hCl,hchain⟩ := exists_closed_shift_hull h
  let j := M.automorphism hS (-2)
  let U := M.indIn 0
  let B := M.indIn (-1)
  have hj : j.toFun U = M.indIn (-2) := by
    change M.shiftMap (-2) (M.indIn 0) = M.indIn (-2)
    simpa using M.shiftMap_ind hS (-2) 0
  have hO : IsOmega M.hmem (M.fixedIn 2) := by
    simpa [markerCode,update] using marker_hull_eval M hF .omega
  have hc : M.hmem (M.fixedIn 1) (M.fixedIn 2) := marker_hull_eval M hF .member
  have hns : ∀ n, M.fixedIn 1 ≠ numeral hZ n := by
    intro n hn
    have hh := marker_hull_eval M hF (.avoid n)
    change M.fixedIn 1 ≠ M.fixedIn (n+3) at hh
    rw [marker_slots M hZ hF n] at hh
    exact hh hn
  let d : Data M.hmem :=
    ⟨hZ,j,M.fixedIn 2,M.fixedIn 1,U,B,hO,hc,hns,(hCl 0).1,(hCl (-1)).1,
      by rw [hj]; exact (hCl (-2)).1,
      by rw [hj]; exact hchain (-2) (-1) (by decide),hchain (-1) 0 (by decide)⟩
  refine ⟨M.Hull,M.hmem,d,⟨⟨fun k => M.shiftMap (2*k),?_,?_,?_,?_⟩⟩⟩
  · intro x; simpa using M.shiftMap_zero hS x
  · intro k l x
    rw [M.shiftMap_comp hS,show 2*k+2*l=2*(k+l) by omega]
  · intro k x y; exact M.shiftMap_mem hS (2*k) x y
  · intro x; rfl

end ZFCConcrete
end NFUTopos
