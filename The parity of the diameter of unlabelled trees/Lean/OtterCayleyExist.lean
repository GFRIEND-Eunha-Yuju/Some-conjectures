import Mathlib

open PowerSeries

namespace Walsh.Otter

/-- The Cayley series is the compositional inverse of X exp(1-X). -/
theorem cayley_exists : ∃ T : PowerSeries ℝ, constantCoeff T = 0 ∧
    T = C (Real.exp (-1)) * X * PowerSeries.subst T (PowerSeries.exp ℝ) := by
  have hc : IsUnit (C (Real.exp (-1)) : PowerSeries ℝ) :=
    (isUnit_iff_ne_zero.mpr (Real.exp_ne_zero (-1))).map PowerSeries.C
  obtain ⟨u, hu⟩ := hc.mul (isUnit_exp ℝ)
  let P : PowerSeries ℝ := X * (↑(u⁻¹) : PowerSeries ℝ)
  have h0 : constantCoeff P = 0 := by simp [P]
  have h1 : IsUnit (coeff 1 P) := by
    rw [show (1 : ℕ) = 0 + 1 by rfl]
    dsimp only [P]
    rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff]
    exact (u⁻¹).isUnit.map constantCoeff
  let T := P.substInvOfIsUnit h1
  have ht : HasSubst T := HasSubst.substInvOfIsUnit P h1
  have he : subst T P = X := P.subst_substInvOfIsUnit_right h0 h1
  refine ⟨T, constantCoeff_substInvOfIsUnit P h1, ?_⟩
  have h : P * (↑u : PowerSeries ℝ) = X := by simp [P, mul_assoc]
  calc
    T = subst T (P * (↑u : PowerSeries ℝ)) := by rw [h, subst_X ht]
    _ = X * (C (Real.exp (-1)) * subst T (exp ℝ)) := by
      rw [subst_mul ht, he, hu, subst_mul ht, subst_C]
      rfl
    _ = _ := by ring

end Walsh.Otter
