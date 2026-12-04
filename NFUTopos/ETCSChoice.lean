import NFUTopos.ETCSBridge
import NFUTopos.ZFCConcrete

namespace NFUTopos.ZFCConcrete
open ZFFormula
universe u
variable {W : Type u} {m : W → W → Prop}
open Data (taggedPairCode eval_taggedPair)

/-- Input slots 0 and 1 are the output value and its fiber. Slot 2 is
the source graph and slot 3 is the marker used for NFU ordered pairs. -/
def fiberCode : ZFFormula :=
  .all 4 ((.mem 4 1 : ZFFormula).iff
    ((.mem 4 2 : ZFFormula).conj (.ex 5 (taggedPairCode 5 0 3 4))))

theorem eval_fiberCode (d : Data m) (v : Nat → W) :
    fiberCode.eval m v ↔ ∀ e, m e (v 1) ↔ m e (v 2) ∧ ∃ x, e = ZFFiniteRecursion.opair d.zfc (v 3) (ZFFiniteRecursion.opair d.zfc x (v 0)) := by
  simp [fiberCode, update, eval_taggedPair d.zfc, Data.pairVal, Data.tag]

theorem fiber_family (d : Data m) (B G : W) :
    ∃ C, ∀ f, m f C ↔ ∃ y, m y B ∧
      ∀ e, m e f ↔ m e G ∧ ∃ x, e = d.pairVal x y := by
  let v : Nat → W := fun i => if i = 2 then G else d.V
  have he (y f : W) : fiberCode.eval m (update (update v 0 y) 1 f) ↔
      ∀ e, m e f ↔ m e G ∧ ∃ x, e = d.pairVal x y := by
    simp [eval_fiberCode d, update, v, Data.pairVal, Data.tag]
  have hex (y : W) : ∃ f, ∀ e, m e f ↔ m e G ∧ ∃ x, e = d.pairVal x y := by
    let p := ZFFormula.ex 5 (taggedPairCode 5 0 3 4)
    obtain ⟨f,hf⟩ := d.zfc.separation p (update v 0 y) 4 G
    refine ⟨f,fun e => (hf e).trans ?_⟩
    simp [p, update, v, eval_taggedPair d.zfc, Data.pairVal, Data.tag]
  obtain ⟨C,hC⟩ := d.zfc.replacement fiberCode v 0 1 B (by decide) (by
    intro y _
    obtain ⟨f,hf⟩ := hex y
    refine ⟨f,(he y f).mpr hf,?_⟩
    intro f' hf'
    exact d.zfc.extensionality _ _ (fun e => ((he y f').mp hf' e).trans (hf e).symm))
  exact ⟨C,fun f => by simpa only [he] using hC f⟩

namespace Data

variable (d : Data m) (hN : d.presentation.expansion.Axioms)
local notation "M" => ETCSBridge.theory hN

theorem ambient_choice : (M).AmbientChoice := by
  intro a b g _ hb hg hsurj
  obtain ⟨B,hB⟩ := (d.represent (fun y => (M).mem y b)).mpr ⟨b,hb,fun _ => Iff.rfl⟩
  obtain ⟨G,hG⟩ := (d.represent (fun e => (M).mem e g)).mpr ⟨g,hg.set,fun _ => Iff.rfl⟩
  obtain ⟨C,hC⟩ := fiber_family d B G
  have members {f y e : W} (hf : ∀ e, m e f ↔ m e G ∧ ∃ x, e = d.pairVal x y)
      (he : m e f) :
      ∃ x z : d.El, z.val = y ∧ e = ((M).pair x z).val ∧ (M).Edge g x z := by
    obtain ⟨hG',x,hx⟩ := (hf e).mp he
    obtain ⟨w,hw,hwg⟩ := (hG e).mp hG'
    obtain ⟨x',z',he',_,_⟩ := hg.typed w hwg
    have heq : d.pairVal x'.val z'.val = d.pairVal x y := by
      exact (congrArg Subtype.val he').symm.trans (hw.trans hx)
    have hz := (ZFFiniteRecursion.opair_inj d.zfc (ZFFiniteRecursion.opair_inj d.zfc heq).2).2
    exact ⟨x',z',hz,hw.symm.trans (congrArg Subtype.val he'),(by change (M).mem ((M).pair x' z') g; rwa [← he'])⟩
  have into {f : W} {x y : d.El}
      (hf : ∀ e, m e f ↔ m e G ∧ ∃ z, e = d.pairVal z y.val)
      (he : (M).Edge g x y) : m ((M).pair x y).val f :=
    (hf _).mpr ⟨(hG _).mpr ⟨_,rfl,he⟩,x.val,rfl⟩
  obtain ⟨c,hc⟩ := d.zfc.choice C (by
    intro f hf
    obtain ⟨y,hy,hfy⟩ := (hC f).mp hf
    obtain ⟨z,rfl,hz⟩ := (hB y).mp hy
    obtain ⟨x,hx⟩ := hsurj z hz
    exact ⟨_,into hfy hx⟩) (by
    intro f f' hf hf' hne e he he'
    obtain ⟨y,_,hy⟩ := (hC f).mp hf
    obtain ⟨y',_,hy'⟩ := (hC f').mp hf'
    obtain ⟨x,z,hz,hep,_⟩ := members hy he
    obtain ⟨x',z',hz',hep',_⟩ := members hy' he'
    have hv : d.pairVal x.val z.val = d.pairVal x'.val z'.val := hep.symm.trans hep'
    have hzz := (ZFFiniteRecursion.opair_inj d.zfc (ZFFiniteRecursion.opair_inj d.zfc hv).2).2
    have eyy : y = y' := hz.symm.trans (hzz.trans hz')
    rw [← eyy] at hy'
    exact hne (d.zfc.extensionality _ _ (fun e => (hy e).trans (hy' e).symm)))
  have pick (y : d.El) (hy : (M).mem y b) :
      ∃ x, ((M).Edge g x y ∧ m ((M).pair x y).val c) ∧
          ∀ z, (M).Edge g z y ∧ m ((M).pair z y).val c → z = x := by
    let v : Nat → W := fun i => if i = 0 then y.val else if i = 2 then G else d.V
    obtain ⟨f,hf⟩ := d.zfc.separation (ZFFormula.ex 5 (taggedPairCode 5 0 3 4)) v 4 G
    have hfy (e : W) : m e f ↔ m e G ∧ ∃ x, e = d.pairVal x y.val := by
      simpa [v,update,eval_taggedPair d.zfc,Data.pairVal,Data.tag] using hf e
    have hfC := (hC f).mpr ⟨y.val,(hB _).mpr ⟨y,rfl,hy⟩,hfy⟩
    obtain ⟨e,hef,hec,heu⟩ := hc f hfC
    obtain ⟨x,y',hyy,hep,hgxy⟩ := members hfy hef
    have hyy' : y' = y := Subtype.ext hyy
    subst y'
    refine ⟨x,⟨hgxy,hep ▸ hec⟩,?_⟩
    intro z hz
    have hpair := (heu _ (into hfy hz.1) hz.2).trans hep
    exact Subtype.ext (ZFFiniteRecursion.opair_inj d.zfc (ZFFiniteRecursion.opair_inj d.zfc hpair).2).1
  obtain ⟨k,hk,hkc⟩ := (d.represent (fun e => m e.val c)).mp (by
    have hi := d.internal_sep (.mem 0 1) (fun _ => c) 0
    simpa [ZFFormula.eval,update] using hi)
  let P (y x : d.El) := (M).Edge g x y ∧ m ((M).pair x y).val c
  let f : NFUETCS.Formula d.El := .conj (NFUETCS.Theory.edgeF 0 2 1 g)
    (.member (.pair (.var (t := 0) 2) (.var (t := 0) 1)) (.param (t := 1) k))
  obtain ⟨r,hr⟩ := (M).makeGraph 0 f P (by
    intro e
    change (NFUETCS.Theory.graphF 0 f).eval (M).L (NFUETCS.put (M).valuation 0 0 e) ↔ _
    simp only [NFUETCS.Theory.graphF, f, NFUETCS.Theory.edgeF, NFUETCS.Theory.v,
      NFUETCS.Theory.k, NFUETCS.Formula.eval, NFUETCS.Term.eval, NFUETCS.put]
    have hkc' (w : d.El) : (M).L.mem w k ↔ m w.val c := hkc w
    simp [P,NFUETCS.Theory.Edge,NFUETCS.Theory.pair,NFUETCS.Theory.mem,hkc'])
  have hm : (M).MapOn b a r := (M).map_of_spec hr
    (fun _ _ h => ⟨((M).bounds hg h.1).2,((M).bounds hg h.1).1⟩)
    (fun y hy => by obtain ⟨x,hx,_⟩ := pick y hy; exact ⟨x,hx⟩)
    (fun y x z hx hz => by
      obtain ⟨w,_,hw⟩ := pick y ((M).bounds hg hx.1).2
      exact (hw x hx).trans (hw z hz).symm)
  refine ⟨r,hm,?_⟩
  intro y z
  constructor
  · rintro ⟨x,hrx,hgx⟩
    have hp := ((M).edge_spec hr y x).mp hrx
    exact ⟨((M).bounds hg hp.1).2,hg.single hp.1 hgx⟩
  · rintro ⟨hy,rfl⟩
    obtain ⟨x,hx,_⟩ := pick y hy
    exact ⟨x,((M).edge_spec hr y x).mpr hx,hx.1⟩

end Data
end NFUTopos.ZFCConcrete
