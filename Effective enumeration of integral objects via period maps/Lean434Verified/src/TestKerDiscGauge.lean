import TestKerActualSmooth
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
open GraphReadScalar
set_option maxHeartbeats 1800000
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : Type} [TopologicalSpace X] [Plots X] {x : X} {n : ℕ} {k : ℤ}
local notation "𝕋" => PiTensorProduct ℂ (fun _ : ι ↦ V)

private theorem higher_error {E : Type} [AddCommGroup E] [Module ℂ E] (D : HodgeGrading ℂ E)
    {v : E} (hv : v ∈ D.step k) : v - D.proj k v ∈ D.step (k+1) := by
  apply (proj_zero_iff D ((D.step k).sub_mem hv (D.piece_le_step le_rfl (D.proj_mem k _)))).mp
  rw [map_sub, D.proj_piece k k _ (D.proj_mem k _), ite_eq_left rfl, sub_self]

omit [DecidableEq ι] [Fintype ι] in
private theorem forward_self_apply (B : Flag M) (z : 𝕋) : tensorForward ι B B z = z := by
  simpa only [tensorBack_self, LinearMap.id_apply] using tensorForward_back B.mem_hood z

/-- Subtract a moving higher-step section. Its derivative is in the old step by
transversality, so the centre becomes pure without losing the kernel condition. -/
theorem pure_centre {q : X → Flag M} {A : Set X} {v : X → 𝕋} (hy : HasDim x n)
    (hx : x ∈ A) (hq : HolAt q x) (hh : ChartHorizontal A q)
    (hv : ∀ l : Dual ℂ 𝕋, HolAt (fun y ↦ l (v y)) x)
    (hm : ∀ᶠ y in 𝓝 x, v y ∈ (total ι (q y)).step k)
    (hd : ∀ w, tensorDerHol v x w ∈ (total ι (q x)).step k) :
    ∃ u : X → 𝕋, (∀ l : Dual ℂ 𝕋, HolAt (fun y ↦ l (u y)) x) ∧
      u x ∈ (total ι (q x)).piece k ∧ (∀ w, tensorDerHol u x w ∈ (total ι (q x)).step k) ∧
      ∀ᶠ y in 𝓝 x, u y ∈ (total ι (q y)).step k ∧
        (total ι (q y)).proj k (u y) = (total ι (q y)).proj k (v y) := by
  let D := total ι (q x)
  let z := v x - D.proj k (v x)
  let g := fun y ↦ tensorForward ι (q x) (q y) z
  have hg (l : Dual ℂ 𝕋) : HolAt (fun y ↦ l (g y)) x :=
    hol_tensorForward hq (q x).mem_hood (u := fun _ ↦ z) (fun _ ↦ regAt_const) l
  have hgm (y) : g y ∈ (total ι (q y)).step (k+1) :=
    tensorForward_mem _ _ (higher_error D hm.self_of_nhds)
  let u := fun y ↦ v y - g y
  have hu (l : Dual ℂ 𝕋) : HolAt (fun y ↦ l (u y)) x := by
    simp only [u, map_sub]
    exact (hv l).sub (hg l)
  refine ⟨u, hu, ?_, ?_, ?_⟩
  · simp only [u, g, forward_self_apply, z, sub_sub_cancel]
    exact D.proj_mem k _
  · intro w
    have hgd := (tensorDerHol_step (v := g) hy hx hq hh hg (Eventually.of_forall hgm) w).1
    rw [add_sub_cancel_right] at hgd
    have he : tensorDerHol u x w = tensorDerHol v x w - tensorDerHol g x w := by
      apply sub_eq_zero.mp
      apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
      intro l
      rw [map_sub, map_sub, tensorDerHol_probe hy hu, tensorDerHol_probe hy hv,
        tensorDerHol_probe hy hg, sub_eq_zero]
      simp only [u, map_sub]
      rw [derHol_sub (hv l) (hg l)]
    rw [he]
    exact (D.step k).sub_mem (hd w) hgd
  · filter_upwards [hm] with y hmy
    let T := total ι (q y)
    refine ⟨(T.step k).sub_mem hmy (T.step_antitone (by omega) (hgm y)), ?_⟩
    rw [show u y = v y - g y from rfl, map_sub, T.proj_below (show k < k+1 by omega) (hgm y), sub_zero]

/-- Pull back the intrinsic tensor differential to an honest complex disc. -/
theorem tensorDerHol_disc {v : X → 𝕋} {c : ℂ → X} (hc : HolAt c 0)
    (hv : ∀ a : Dual ℂ 𝕋, HolAt (fun z ↦ a (v z)) (c 0)) (t : ℂ) :
    tensorDerHol v (c 0) (dHol c 0 ((tgModel (0 : ℂ)).symm t)) = tensorFDeriv (v ∘ c) 0 t := by
  classical
  let b := Basis.piTensorProduct (fun _ : ι ↦ finBasis ℂ V)
  unfold tensorDerHol tensorFDeriv
  rw [LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.smulRight_apply, LinearMap.smulRight_apply, derHol_dHol (hv (b.coord i)) hc]
  exact congrArg (fun a : ℂ ↦ a • b i) (derHol_tgModel_symm ((hv (b.coord i)).comp hc) t)

/-- The linear-in-the-parameter correction changes no projected column at
any point. It removes the higher part of the first jet at the disc centre. -/
theorem pure_first_jet {F : ℂ → Flag M} {v : ℂ → 𝕋} (hF : HolAt F 0)
    (hv : ∀ l : Dual ℂ 𝕋, HolAt (fun t ↦ l (v t)) 0)
    (hm : ∀ᶠ t in 𝓝 0, v t ∈ (total ι (F t)).step k)
    (hd : tensorFDeriv v 0 1 ∈ (total ι (F 0)).step k) :
    ∃ u : ℂ → 𝕋, (∀ l : Dual ℂ 𝕋, HolAt (fun t ↦ l (u t)) 0) ∧ u 0 = v 0 ∧
      tensorFDeriv u 0 1 ∈ (total ι (F 0)).piece k ∧
      ∀ᶠ t in 𝓝 0, u t ∈ (total ι (F t)).step k ∧
        (total ι (F t)).proj k (u t) = (total ι (F t)).proj k (v t) := by
  let D := total ι (F 0)
  let z := tensorFDeriv v 0 1 - D.proj k (tensorFDeriv v 0 1)
  let g := fun t ↦ tensorForward ι (F 0) (F t) z
  have hg (l : Dual ℂ 𝕋) : HolAt (fun t ↦ l (g t)) 0 :=
    hol_tensorForward hF (F 0).mem_hood (u := fun _ ↦ z) (fun _ ↦ regAt_const) l
  have hgm (t) : t • g t ∈ (total ι (F t)).step (k+1) :=
    Submodule.smul_mem _ t (tensorForward_mem _ _ (higher_error D hd))
  let u := fun t ↦ v t - t • g t
  have hu (l : Dual ℂ 𝕋) : HolAt (fun t ↦ l (u t)) 0 := by
    simp only [u, map_sub, map_smul, smul_eq_mul]
    exact (hv l).sub (regAt_id.mul (hg l))
  refine ⟨u, hu, by simp [u], ?_, ?_⟩
  · have he : tensorFDeriv u 0 1 = tensorFDeriv v 0 1 - z := by
      apply sub_eq_zero.mp
      apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
      intro l
      have ha := (hv l).analyticAt.differentiableAt
      have hb := (hg l).analyticAt.differentiableAt
      rw [map_sub, map_sub, tensorFDeriv_probe (fun a ↦ (hu a).analyticAt.differentiableAt),
        tensorFDeriv_probe (fun a ↦ (hv a).analyticAt.differentiableAt), sub_eq_zero]
      simp only [u, map_sub, map_smul, smul_eq_mul]
      have hm : DifferentiableAt ℂ (fun t ↦ t * l (g t)) 0 := differentiableAt_id.mul hb
      have hi : DifferentiableAt ℂ (fun t : ℂ ↦ t) 0 := differentiableAt_id
      rw [fderiv_fun_sub ha hm, fderiv_fun_mul hi hb]
      simp [g, forward_self_apply]
    rw [he, show z = tensorFDeriv v 0 1 - D.proj k (tensorFDeriv v 0 1) from rfl, sub_sub_cancel]
    exact D.proj_mem k _
  · filter_upwards [hm] with t hmt
    let T := total ι (F t)
    refine ⟨(T.step k).sub_mem hmt (T.step_antitone (by omega) (hgm t)), ?_⟩
    rw [show u t = v t - t • g t from rfl, map_sub, T.proj_below (show k < k+1 by omega) (hgm t), sub_zero]
end Positive.Active.Deng.SatSingular.GraphKernel
end
