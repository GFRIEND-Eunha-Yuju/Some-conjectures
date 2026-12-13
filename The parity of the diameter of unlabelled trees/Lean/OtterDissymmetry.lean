import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

open PowerSeries

namespace Walsh.Otter

/-- After rescaling, the quadratic term in the dissymmetry identity is a
Cauchy product. The diagonal correction remains supported at even indices. -/
theorem dissymmetry (r u : ℕ → ℝ) (ρ : ℝ)
    (hd : ∀ n : ℕ, 2 * u n = 2 * r n + (if Even n then r (n/2) else 0) -
      ∑ k ∈ Finset.range (n+1), r k * r (n-k))
    (n : ℕ) :
    let R := PowerSeries.mk (fun k => r k * ρ ^ k)
    u n * ρ ^ n = coeff n (R - C (1/2) * R^2) +
      (if Even n then r (n/2) else 0) * ρ^n / 2 := by
  intro R
  have hc (i : ℕ) : coeff i R = r i * ρ ^ i := coeff_mk i _
  have hq : coeff n (R ^ 2) =
      (∑ k ∈ Finset.range (n+1), r k * r (n-k)) * ρ^n := by
    rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hkn := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    simp only [hc]
    rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hkn]
  rw [map_sub, coeff_C_mul, hq, hc]
  linear_combination (ρ ^ n / 2) * hd n

end Walsh.Otter
