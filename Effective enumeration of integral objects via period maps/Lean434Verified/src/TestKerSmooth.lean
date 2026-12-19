import PMKerGram42
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Bridge434.Jac Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.Analytic.Kahler OAI.NumberTheory.EffectiveVojta
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open Scheme.IdealSheafData
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open Filter Topology Function
set_option maxRecDepth 1940
open scoped ComplexConjugate ContDiff
namespace Positive.Active.Deng.GraphReadFree
open Higgs.Plucker HodgeAdapter TensorGrading GradeDet GraphReadChart PiTensorProduct
open Q478.Twelve.CentralPolarization Q478.Twelve.PolarizedDifferential
open private inner_tprod from DengGraphReadFree
set_option maxHeartbeats 2000000
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {ι : Type} [Fintype ι] [DecidableEq ι]
    {n : ℕ} {F : Cn n → Flag M} {x : Cn n}
local notation "𝕋" => PiTensorProduct ℂ (fun _ : ι ↦ V)

private theorem real_Q (h : Horizontal (fun z ↦ (F z).fil) x) (p : ℤ)
    {a : Cn n → V} (ha : AnalyticAt ℝ a x) :
    AnalyticAt ℝ (fun z ↦ (F z).Q p (a z)) x := by
  have hq : AnalyticAt ℝ (fun z ↦ (F z).Q p) x :=
    (Horizontal.analyticAt_P h p).sub (Horizontal.analyticAt_P h (p+1))
  have hb := (ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).analyticAt_bilinear
    ((F x).Q p,a x)
  exact hb.comp (f := fun z ↦ ((F z).Q p,a z)) (hq.prod ha)

private theorem smooth_scalar {a : Cn n → V} (ha : AnalyticAt ℝ a x) (l : Dual ℂ V) :
    SmoothAt (fun z ↦ l (a z)) x := by
  have h := (l.toContinuousLinearMap.restrictScalars ℝ).analyticAt (a x)
  have hl : AnalyticAt ℝ (fun z ↦ l (a z)) x := h.comp (f := a) ha
  exact smoothAt_iff.mpr (hl.eventually_analyticAt.mono fun _ hy ↦ hy.contDiffAt)

private theorem smooth_form (M : Model V) {a b : Cn n → V} (ha : AnalyticAt ℝ a x)
    (hb : AnalyticAt ℝ b x) : SmoothAt (fun z ↦ M.form (a z) (b z)) x := by
  let e := finBasis ℂ V
  have eq (z) : M.h (a z) (b z) = ∑ i, conj (e.coord i (a z)) * M.h (e i) (b z) := by
    conv_lhs => lhs; arg 2; rw [← e.sum_repr (a z)]
    simp only [map_sum,map_smulₛₗ,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
      Basis.coord_apply]
  simp only [Model.form_apply,eq]
  exact RegAt.sum fun i _ ↦ (smooth_scalar ha (e.coord i)).conj.mul (smooth_scalar hb (M.h (e i)))

/-- A finite sum over weight assignments. No regularity of the chosen
orthonormal coordinates is used, even for moving mixed projections. -/
theorem smooth_inner_proj_tprod (h : Horizontal (fun z ↦ (F z).fil) x) (k : ℤ) (v w : ι → V) :
    SmoothAt (fun z ↦
      inner ℂ (tensorHodgeCoords (F z) ι ((total ι (F z)).proj k (tprod ℂ v)))
        (tensorHodgeCoords (F z) ι ((total ι (F z)).proj k (tprod ℂ w)))) x := by
  simp only [proj_tprod, map_sum, sum_inner, inner_sum, inner_tprod]
  apply RegAt.sum
  intro i _
  apply RegAt.sum
  intro j _
  apply RegAt.prod
  intro l _
  apply RegAt.sum
  intro p _
  apply RegAt.mul regAt_const
  apply smooth_form
  · exact real_Q h _ (real_Q h _ analyticAt_const)
  · exact real_Q h _ (real_Q h _ analyticAt_const)

/-- Upgrade the actual projected tensor pairing from continuity to smoothness
for a horizontal period chart. The tensor source has no norm. -/
theorem smoothAt_proj_inner (h : Horizontal (fun z ↦ (F z).fil) x) (k : ℤ) {u v : Cn n → 𝕋}
    (hu : ∀ l : Dual ℂ 𝕋, HolAt (fun y ↦ l (u y)) x)
    (hv : ∀ l : Dual ℂ 𝕋, HolAt (fun y ↦ l (v y)) x) :
    SmoothAt (fun y ↦ inner ℂ
      (tensorHodgeCoords (F y) ι ((total ι (F y)).proj k (u y)))
      (tensorHodgeCoords (F y) ι ((total ι (F y)).proj k (v y)))) x := by
  let b := finBasis ℂ V
  let c := Basis.piTensorProduct (fun _ : ι ↦ b)
  have expand (z : 𝕋) : z = ∑ j, c.coord j z • tprod ℂ (fun i ↦ b (j i)) := by
    simpa only [Basis.coord_apply, c, Basis.piTensorProduct_apply] using (c.sum_repr z).symm
  conv =>
    arg 2
    ext y
    rw [expand (u y), expand (v y)]
  simp only [map_sum, map_smul, sum_inner, inner_sum]
  simp only [inner_smul_left, inner_smul_right]
  apply RegAt.sum
  intro j _
  apply RegAt.sum
  intro i _
  exact (hv (c.coord j)).smoothAt.mul ((hu (c.coord i)).smoothAt.conj.mul
    (smooth_inner_proj_tprod h k (fun l ↦ b (i l)) (fun l ↦ b (j l))))
end Positive.Active.Deng.GraphReadFree
end
