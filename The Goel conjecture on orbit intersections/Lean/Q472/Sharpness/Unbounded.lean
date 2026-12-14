import Q472.Sharpness.Equation
import Q472.Sharpness.Projection
import Q472.Sharpness.Quadratic
import Q472.Sharpness.Subsum

/-!
The scalar all-solutions height claim in §6, with nondegeneracy meaning
that no nonempty proper subsum vanishes. The statement uses the standard
number-field height of a projective point divided by the field degree.
-/

namespace Q472.Sharpness.Unbounded

theorem height_unbounded {K : Type*} [Field K] [NumberField K]
    (u : K) (hu : u ≠ 0) (hs : u + u⁻¹ = 3)
    (hinf : ∀ k : ℕ, 0 < k → u ^ k ≠ 1) (B : ℝ) :
    ∃ (n m : ℕ) (hn : 0 < n), 0 < m ∧
      (n : K) * 1 ^ n = (m : K) * u ^ m + (m : K) * (u⁻¹) ^ m ∧
      Subsum.NoProperZero ((n : K) * 1 ^ n) (-((m : K) * u ^ m)) (-((m : K) * (u⁻¹) ^ m)) ∧
      B < Projectivization.logHeight (Projection.point u n m hn) / Module.finrank ℚ K := by
  have hpos : 0 < 2 * Height.logHeight₁ u / (Module.finrank ℚ K : ℝ) :=
    div_pos (mul_pos (by norm_num) (Projection.positive_height u hu hinf))
      (Projection.degree_pos K)
  obtain ⟨m, hm⟩ := exists_nat_gt (max 0 (B / (2 * Height.logHeight₁ u / Module.finrank ℚ K)))
  obtain ⟨hm0, hmb⟩ := max_lt_iff.mp hm
  have hm' : 0 < m := by exact_mod_cast hm0
  obtain ⟨n, hn, he⟩ := Equation.solution u hu hs m hm'
  exact ⟨n, m, hn, hm', he, Subsum.noProperZero_of_solution u hu n m hn hm' he,
    lt_of_lt_of_le ((div_lt_iff₀ hpos).mp hmb) (Projection.absolute_lower_bound u n m hn hm')⟩

open Quadratic in
/-- The field and all three bases are fixed before the height bound is chosen. -/
theorem scalar_counterexample :
    IsIntegral ℤ u ∧ IsIntegral ℤ u⁻¹ ∧ u ≠ 0 ∧ u + u⁻¹ = 3 ∧
    (∀ k : ℕ, 0 < k → u ^ k ≠ 1) ∧
    ∀ B : ℝ, ∃ (n m : ℕ) (hn : 0 < n), 0 < m ∧
      (n : K) * 1 ^ n = (m : K) * u ^ m + (m : K) * (u⁻¹) ^ m ∧
      Subsum.NoProperZero ((n : K) * 1 ^ n) (-((m : K) * u ^ m)) (-((m : K) * (u⁻¹) ^ m)) ∧
      B < Projectivization.logHeight (Projection.point u n m hn) / Module.finrank ℚ K :=
  ⟨unit_integral.1, unit_integral.2, unit_ne_zero, unit_sum, unit_infinite,
    height_unbounded u unit_ne_zero unit_sum unit_infinite⟩

end Q472.Sharpness.Unbounded
