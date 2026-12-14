import Mathlib

namespace Q476.Growth

open Polynomial

/-- A real algebraic number is a simple root of a rational polynomial. -/
theorem simple_real_factor {x : ℝ} (hx : IsAlgebraic ℚ x) :
    ∃ (p : Polynomial ℚ) (q : Polynomial ℝ),
      p.map (algebraMap ℚ ℝ) = (Polynomial.X - Polynomial.C x) * q ∧ q.eval x ≠ 0 := by
  have root : ((minpoly ℚ x).map (algebraMap ℚ ℝ)).IsRoot x := by
    rw [IsRoot, eval_map_algebraMap, minpoly.aeval]
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr root
  refine ⟨minpoly ℚ x, q, hq, ?_⟩
  have sep : ((minpoly ℚ x).map (algebraMap ℚ ℝ)).Separable :=
    (minpoly.irreducible (isAlgebraic_iff_isIntegral.mp hx)).separable.map
  rw [hq] at sep
  obtain ⟨a, b, hab⟩ := sep.isCoprime
  intro hzero
  have heval := congrArg (Polynomial.eval x) hab
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, hzero,
    mul_zero, add_zero, eval_one, zero_ne_one] at heval

end Q476.Growth
