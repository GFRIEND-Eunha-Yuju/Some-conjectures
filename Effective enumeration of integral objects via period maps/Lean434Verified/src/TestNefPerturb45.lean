import TestDualIso45

/-! # Positive-square perturbations along a single ray on a surface -/

open AlgebraicGeometry CategoryTheory Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
set_option autoImplicit false

namespace Positive.Active.Deng.SatSingular.DualCurve45

variable {X : Scheme.{0}} (π : X ⟶ Sp ℂ) [IsProjective π] [Smooth π] [IsIntegral X]
    (dim : topologicalKrullDim X = 2) (z A : NOne X)

private theorem perturb_square (t : ℝ) :
    pair π dim (z + t • A) (z + t • A) =
      pair π dim z z + 2 * t * pair π dim z A + t ^ 2 * pair π dim A A := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [pair_symm π dim A z]
  ring

/-- Testing `z` against the positive-square part of this ray forces `z² ≥ 0`. -/
theorem pair_self_nonneg_of_perturb
    (hA : 0 < pair π dim A A) (hzA : 0 ≤ pair π dim z A)
    (h : ∀ t : ℝ, 0 < t → 0 < pair π dim (z + t • A) (z + t • A) →
      0 ≤ pair π dim z (z + t • A)) :
    0 ≤ pair π dim z z := by
  by_contra! hd
  let d := pair π dim z z
  let e := pair π dim z A
  let a := pair π dim A A
  change d < 0 at hd
  change 0 ≤ e at hzA
  change 0 < a at hA
  have test (t : ℝ) (ht : 0 < t) (hq : 0 < d + 2 * t * e + t ^ 2 * a) :
      0 ≤ d + t * e := by
    have ht' := h t ht (by rw [perturb_square]; exact hq)
    rw [map_add, map_smul, smul_eq_mul] at ht'
    exact ht'
  rcases hzA.eq_or_lt with he | he
  · -- When e = 0 the mixed pairing stays negative, even for large t.
    let t := 1 + (-d) / a
    have ht1 : 1 < t := lt_add_of_pos_right 1 (div_pos (neg_pos.mpr hd) hA)
    have ht := zero_lt_one.trans ht1
    have hta : t * a = a + -d := by
      dsimp only [t]
      rw [add_mul, one_mul, div_mul_cancel₀ _ hA.ne']
    have hsq : t * a < t ^ 2 * a := by
      rw [sq, mul_assoc]
      exact lt_mul_of_one_lt_left (mul_pos ht hA) ht1
    have hn := test t ht (by rw [← he, mul_zero]; linarith only [hta, hsq, hA])
    rw [← he, mul_zero, add_zero] at hn
    exact hd.not_ge hn
  · -- Here t * e = -3d/4, so d + 2te > 0 but d + te < 0.
    let t := -3 * d / (4 * e)
    have hden : 0 < 4 * e := by positivity
    have ht : 0 < t := div_pos (by linarith only [hd]) hden
    have hte : t * (4 * e) = -3 * d := div_mul_cancel₀ _ hden.ne'
    have hn := test t ht (by linarith only [hd, hte, mul_pos (sq_pos_of_pos ht) hA])
    linarith only [hd, hte, hn]

/-- With `z² ≥ 0` every positive perturbation has positive square. Only the
real affine function `t ↦ F z + t * F A` needs to be continuous at zero. -/
theorem nonpos_of_perturb (F : NOne X →ₗ[ℝ] ℝ)
    (hA : 0 < pair π dim A A) (hzA : 0 ≤ pair π dim z A) (hz : 0 ≤ pair π dim z z)
    (h : ∀ t : ℝ, 0 < t → 0 < pair π dim (z + t • A) (z + t • A) →
      F (z + t • A) ≤ 0) : F z ≤ 0 := by
  have hc : Continuous (fun t : ℝ ↦ F z + t * F A) := by fun_prop
  have hlim : Tendsto (fun t : ℝ ↦ F z + t * F A) (𝓝[>] 0) (𝓝 (F z)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto' 0 (F z) (by simp))
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have hq : 0 < pair π dim (z + t • A) (z + t • A) := by
    rw [perturb_square]
    exact add_pos_of_nonneg_of_pos (add_nonneg hz (mul_nonneg (by positivity) hzA))
      (mul_pos (sq_pos_of_pos ht) hA)
  simpa only [map_add, map_smul, smul_eq_mul] using h t ht hq

end Positive.Active.Deng.SatSingular.DualCurve45
