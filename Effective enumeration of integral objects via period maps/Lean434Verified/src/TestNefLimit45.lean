import TestDualIso45

/-! # Limits of normalized self-intersections on a surface -/

open AlgebraicGeometry CategoryTheory Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
set_option autoImplicit false

namespace Positive.Active.Deng.SatSingular.DualCurve45

variable {X : Scheme.{0}} (π : X ⟶ Sp ℂ) [IsProjective π] [Smooth π] [IsIntegral X]
    (dim : topologicalKrullDim X = 2) (z : NOne X) (L : ℕ → X.Line)

/-- Expand just the first slot in a finite basis. Both factors of each summand
are evaluations of fixed linear functionals, so no topology on `NOne X` is needed. -/
theorem tendsto_pair_self
    (h : ∀ F : NOne X →ₗ[ℝ] ℝ,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * F (numClass (L n))) atTop (𝓝 (F z))) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ 2 * pair π dim (numClass (L n)) (numClass (L n)))
      atTop (𝓝 (pair π dim z z)) := by
  have := PicOne44Finite.nOne_finite π
  let b := Module.finBasis ℝ (NOne X)
  have expand (v : NOne X) :
      pair π dim v v = ∑ i, b.coord i v * pair π dim (b i) v := by
    simpa only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, Module.Basis.coord_apply] using
      congrArg (fun w ↦ pair π dim w v) (b.sum_repr v).symm
  have scaled (n : ℕ) :
      ((n : ℝ)⁻¹) ^ 2 * pair π dim (numClass (L n)) (numClass (L n)) =
        ∑ i, ((n : ℝ)⁻¹ * b.coord i (numClass (L n))) *
          ((n : ℝ)⁻¹ * pair π dim (b i) (numClass (L n))) := by
    rw [expand, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_two, mul_mul_mul_comm]
  simp_rw [scaled, expand z]
  exact tendsto_finsetSum _ fun i _ ↦ (h (b.coord i)).mul (h (pair π dim (b i)))

/-- A strictly positive limiting square gives eventually positive, unscaled squares. -/
theorem eventually_pair_self_pos
    (h : ∀ F : NOne X →ₗ[ℝ] ℝ,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * F (numClass (L n))) atTop (𝓝 (F z)))
    (hz : 0 < pair π dim z z) :
    ∀ᶠ n : ℕ in atTop, 0 < pair π dim (numClass (L n)) (numClass (L n)) := by
  filter_upwards [(tendsto_pair_self π dim z L h).eventually (lt_mem_nhds hz)] with n hn
  exact pos_of_mul_pos_right hn (sq_nonneg _)

end Positive.Active.Deng.SatSingular.DualCurve45
