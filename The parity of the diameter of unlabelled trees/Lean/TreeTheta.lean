import Mathlib
namespace Walsh
open PowerSeries
noncomputable def theta (A : PowerSeries ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => (n : ℝ) * coeff n A
@[simp] theorem coeff_theta (A : PowerSeries ℝ) (n : ℕ) :
    coeff n (theta A) = (n : ℝ) * coeff n A := by
  simp [theta]
theorem theta_sub (A B : PowerSeries ℝ) : theta (A-B) = theta A - theta B := by
  ext n
  simp [mul_sub]
theorem theta_mul (A B : PowerSeries ℝ) :
    theta (A*B) = theta A * B + A * theta B := by
  ext n
  rw [coeff_theta, map_add, coeff_mul, coeff_mul, coeff_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro ij hij
  have hn : (n : ℝ) = (ij.1 : ℝ) + (ij.2 : ℝ) := by
    have he : ij.1 + ij.2 = n := by simpa using hij
    exact_mod_cast he.symm
  rw [hn, coeff_theta, coeff_theta]
  ring
theorem theta_nonneg (A G : PowerSeries ℝ) (hg : ∀ n, 0 ≤ coeff n G)
    (g0 : coeff 0 G = 0) (a0 : 0 ≤ coeff 0 A) (a1 : 0 ≤ coeff 1 A)
    (h : ∀ n, 0 ≤ coeff n (theta A - A - A*G)) (n : ℕ) :
    0 ≤ coeff n A := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn0 : n = 0
    · exact hn0.symm ▸ a0
    by_cases hn1 : n = 1
    · exact hn1.symm ▸ a1
    have hprod : 0 ≤ coeff n (A * G) := by
      rw [coeff_mul]
      apply Finset.sum_nonneg
      intro ij hij
      have he : ij.1 + ij.2 = n := by simpa using hij
      by_cases hj : ij.2 = 0
      · rw [hj, g0, mul_zero]
      exact mul_nonneg (ih ij.1 (by omega)) (hg ij.2)
    have hn : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hh := h n
    rw [map_sub, map_sub, coeff_theta] at hh
    exact nonneg_of_mul_nonneg_right (show 0 ≤ ((n : ℝ) - 1) * coeff n A by
      linarith) (sub_pos.mpr hn)
end Walsh
