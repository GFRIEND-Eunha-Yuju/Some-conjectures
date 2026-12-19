import DengWordFamily
import DengFilteredCoframe

/-! # Detection of line-valued sources on the punctured sheet

The analytic target is a sheaf of actual filtered readings tensored with a
bundle. Its boundary values are detected by the defining punctured germs,
not by an assumption on the rank of the terminal kernel.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 500000
namespace Positive.Active.Deng.WordRead
open BlockRead AlgebraicBlocks FilteredReadings
open private projectRight projectRight_ext offValue_projectRight from DengFilteredCoframe
variable {Y : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt}
    {ι E H : Type} [AddCommGroup E] [Module ℂ E] [NormedAddCommGroup H] [NormedSpace ℂ H]
    {C : FilteredReadings D U ι E H}
    {G N : ModSh.{0,0,0} (HolSheaf Y.ratPt)}
local notation "φ" => Y.π.anHolMap cxPt
local notation "𝓐" => HolSheaf Y.ratPt

private theorem germ_zero {y : Y.ratPt} {f : ∀ z, G z →ₗ[𝓐 z] C.toMod z}
    (hf : G.HomRegAt C.toMod y f)
    (hz : ∀ (p : OffOn D U) (t : G p.val.val), C.offLinear p (f p.val.val t) = 0) :
    f y = 0 := by
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨t,ht,hv⟩ := G.exists_regAt v
  obtain ⟨u,hu⟩ := C.regAt_iff.mp (hf.regAt ht)
  have h : (↑u : Germ (punctOn D y U) E) = ↑(fun _ : OffOn D U ↦ (0 : E)) := by
    apply Germ.coe_eq.mpr
    have hp := (punct_nhds D y).comp (punctOn_val D y U)
    filter_upwards [hp.eventually hu] with p hpu
    exact (C.offValue_rep p hpu).symm.trans (hz p _)
  rw [← hv]
  exact Subtype.ext (hu.self_of_nhds.symm.trans h)

/-- Only the right factor needs to be locally free. -/
theorem analytic_zero (hN : N.VB) (f : G.Hom (C.toMod.tensor N))
    (hz : ∀ (p : OffOn D U) (t : G p.val.val) (e : N p.val.val →ₛₗ[fibreEval p.val.val] ℂ),
      pair (C.offLinear p) e (f p.val.val t) = 0) : f = 0 := by
  refine ModSh.Hom.ext (funext fun y ↦ LinearMap.ext fun v ↦ ?_)
  rw [ModSh.Hom.zero_stalk,LinearMap.zero_apply]
  refine projectRight_ext (B := C.toMod) (y := y) hN fun d ↦ ?_
  obtain ⟨a, ha, ea⟩ := (hN.fp.ihom (𝓐).self).exists_regAt (x := y) d
  have ha' : N.HomRegAt (𝓐).self y a := (hN.fp.regAt_ihom (N := (𝓐).self) (x := y) (f := a)).mp ha
  let k := fun z : Y.ratPt ↦ projectRight (M := N) C.toMod (y := z) (a z)
  have hr : (C.toMod.tensor N).HomRegAt C.toMod y k :=
    (C.toMod.tensorRid.toHom.homRegAt y).comp ((C.toMod.homRegAt_id y).tensor ha')
  have he := germ_zero (C := C) (G := G) (y := y) (f := fun z ↦ (k z).comp (f z))
    (hr.comp (f.homRegAt y)) (by
      intro p t
      exact (offValue_projectRight (C := C) (M := N) p (a p.val.val) (f p.val.val t)).trans (hz p t _))
  have hv := LinearMap.congr_fun he v
  change k y (f y v) = 0 at hv
  have ek : k y = projectRight (M := N) C.toMod d :=
    congrArg (fun e ↦ projectRight (M := N) (y := y) C.toMod e) ea
  rw [ek] at hv
  rw [map_zero,hv]

variable [Smooth Y.π] [IsProjective Y.π]
/-- Algebraic vanishing follows from the ordinary tests of the readings.
The analytification of the logarithmic tensor power is taken in one piece. -/
theorem detect (B : Realization C.toMod) {M : ModSh.{0,0,0} Y.X.𝒪} (hM : M.VB)
    {L : Y.X.Line} (f : L.toMod.Hom (B.alg.tensor M))
    (hz : ∀ (p : OffOn D U) (e : M p.val.val.val.support →ₛₗ[p.val.val.val.evalOs] ℂ),
      pair (read B.u p.val.val (C.offLinear p)) e (f p.val.val.val.support (1 : Y.X.𝒪 p.val.val.val.support)) = 0) :
    f = 0 := by
  let j := (φ).unitMod M
  have hj := (φ).isBC_unitMod M
  apply (line_hom L (B.vb.tensor hM) (B.u.tensor j) (tensor_bc B.vb hM B.bc hj)).1
  have h : ((φ).isBC_mapLine L).baseChange (B.u.tensor j) f = 0 := by
    refine analytic_zero (C := C) (hj.vb hM) _ ?_
    intro p t e
    exact from_one B.u j f p.val.val (C.offLinear p) e (hz p _) t
  rw [h]
  symm
  apply ((φ).isBC_mapLine L).ext_hom
  intro x t
  rw [ModSh.Map.IsBC.baseChange_apply,ModSh.Hom.zero_stalk,LinearMap.zero_apply,map_zero]
  rfl
end Positive.Active.Deng.WordRead
end
