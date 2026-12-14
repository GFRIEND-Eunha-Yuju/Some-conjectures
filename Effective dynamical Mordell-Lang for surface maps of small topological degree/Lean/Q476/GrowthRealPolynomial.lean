import Mathlib
import Q476.GrowthRealFactor

namespace Q476.Growth

open Filter Topology

/-- Choose the sign of a rational polynomial so that its cofactor is positive at the root. -/
private theorem positive_real_factor {x : ℝ} (hx : IsAlgebraic ℚ x) :
    ∃ (p : Polynomial ℚ) (q : Polynomial ℝ),
      p.map (algebraMap ℚ ℝ) = (Polynomial.X - Polynomial.C x) * q ∧ 0 < q.eval x := by
  obtain ⟨p, q, factor, nonzero⟩ := simple_real_factor hx
  rcases lt_or_gt_of_ne nonzero with negative | positive
  · refine ⟨-p, -q, ?_, ?_⟩
    · rw [Polynomial.map_neg, factor, mul_neg]
    · rw [Polynomial.eval_neg]
      exact neg_pos.mpr negative
  · exact ⟨p, q, factor, positive⟩

/-- In a neighborhood of a real algebraic number, the sign of one rational
polynomial decides on which side of the root a point lies, including equality. -/
theorem local_comparison {x : ℝ} (hx : IsAlgebraic ℚ x) :
    ∃ p : Polynomial ℚ, ∀ᶠ y : ℝ in 𝓝 x,
      ((p.map (algebraMap ℚ ℝ)).eval y ≤ 0 ↔ y ≤ x) := by
  obtain ⟨p, q, factor, positive⟩ := positive_real_factor hx
  have nearby : ∀ᶠ y : ℝ in 𝓝 x, 0 < q.eval y :=
    Filter.Tendsto.eventually_const_lt positive q.continuousAt
  refine ⟨p, nearby.mono fun y hy => ?_⟩
  rw [factor, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  constructor
  · intro h
    exact le_of_not_gt fun hxy => (not_lt_of_ge h) (mul_pos (sub_pos.mpr hxy) hy)
  · intro h
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hy.le

end Q476.Growth
