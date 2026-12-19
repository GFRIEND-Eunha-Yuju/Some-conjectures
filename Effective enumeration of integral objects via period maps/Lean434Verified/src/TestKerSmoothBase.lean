import TestKerSmooth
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
namespace Positive.Active.Deng.SatSingular.GraphKernel
open Higgs.Plucker PathGeneration HodgeAdapter TensorGrading GradeDet GraphReadChart GraphReadFree
open Q478.Twelve.CentralPolarization Q478.Twelve.PolarizedDifferential
open private smooth_log from DengSatSingular
set_option maxHeartbeats 1700000
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {ι : Type} [Fintype ι] [DecidableEq ι]
    {X Y : Type} [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
    {x : X} {n r : ℕ}
local notation "𝕋" => PiTensorProduct ℂ (fun _ : ι ↦ V)

theorem smooth_pullback_descend {a : X → Y} (ha : HolIsoAt a x) {g : Y → ℝ}
    (hg : SmoothAt (g ∘ a) x) : SmoothAt g (a x) := by
  obtain ⟨_,b,hb,hl,hr⟩ := ha
  have hs : SmoothAt (g ∘ a) (b (a x)) := by rw [show b (a x) = x from hl.self_of_nhds]; exact hg
  exact (hs.comp hb.smoothAt).congr (hr.mono fun y hy ↦ congrArg g hy)

/-- Intrinsic smoothness in a finite-dimensional smooth chart, proved entrywise.
No tangent vanishing or independence condition is needed for this part. -/
theorem projected_gram_smooth {F : X → Flag M} {A : Set X} (hd : HasDim x n)
    (hF : ChartHorizontal A F) (hx : x ∈ A) (k : ℤ) (u : Fin r → X → 𝕋)
    (hu : ∀ i, ∀ l : Dual ℂ 𝕋, HolAt (fun y ↦ l (u i y)) x) (i j : Fin r) :
    SmoothAt (fun y ↦ inner ℂ
      (tensorHodgeCoords (F y) ι ((total ι (F y)).proj k (u i y)))
      (tensorHodgeCoords (F y) ι ((total ι (F y)).proj k (u j y)))) x := by
  obtain ⟨c,hc⟩ := hd
  have he := c.left_inv hc
  have hh := hF c (c x) (c.map_source hc) (he.symm ▸ hx)
  have hr (i : Fin r) (l : Dual ℂ 𝕋) : HolAt (fun y ↦ l (u i (c.symm y))) (c x) := by
    have ha : HolAt (fun y ↦ l (u i y)) (c.symm (c x)) := by rw [he]; exact hu i l
    exact ha.comp (c.symm_regAt (c.map_source hc))
  have hp := smoothAt_proj_inner (F := F ∘ c.symm) (u := u i ∘ c.symm) (v := u j ∘ c.symm)
    hh k (hr i) (hr j)
  apply (hp.comp (c.regAt hc).smoothAt).congr
  filter_upwards [c.open_source.eventually_mem hc] with y hy
  simp only [Function.comp_apply, c.left_inv hy]

/-- Descend an ordinary-point tensor Gram computation to the original base.
This includes the logarithm, using nonvanishing only at the centre. -/
theorem projected_logdet_smooth {a : X → Y} (ha : HolIsoAt a x)
    {F : X → Flag M} {A : Set X} (hd : HasDim x n) (hF : ChartHorizontal A F) (hx : x ∈ A)
    (k : ℤ) (u : Fin r → X → 𝕋) (hu : ∀ i, ∀ l : Dual ℂ 𝕋, HolAt (fun y ↦ l (u i y)) x)
    (G : Y → Matrix (Fin r) (Fin r) ℂ) (hne : (G (a x)).det ≠ 0)
    (he : ∀ᶠ y in 𝓝 x, G (a y) = Matrix.gram ℂ (fun i ↦
      tensorHodgeCoords (F y) ι ((total ι (F y)).proj k (u i y)))) :
    SmoothAt (fun z ↦ Real.log ‖(G z).det‖) (a x) := by
  apply smooth_pullback_descend ha
  have entry (i j : Fin r) : SmoothAt (fun y ↦ G (a y) i j) x := by
    apply (projected_gram_smooth hd hF hx k u hu i j).congr
    filter_upwards [he] with y hy
    rw [hy,Matrix.gram_apply]
  have hs : SmoothAt (fun y ↦ (G (a y)).det) x := by
    simp only [Matrix.det_apply']
    exact RegAt.sum fun σ _ ↦ RegAt.mul regAt_const (RegAt.prod fun i _ ↦ entry (σ i) i)
  have hn : SmoothAt (fun t : ℂ ↦ ‖t‖) ((G (a x)).det) :=
    smoothAt_iff.mpr ((eventually_ne_nhds hne).mono fun _ hy ↦ contDiffAt_id.norm ℂ hy)
  exact smooth_log (hn.comp (f := fun y ↦ (G (a y)).det) hs) (norm_ne_zero_iff.mpr hne)
end Positive.Active.Deng.SatSingular.GraphKernel
end
