import Mathlib

namespace Q476.Growth

/-- A homogeneous presentation bounds the output height on its domain.
The constant is independent of the point and its representative. -/
theorem polynomial_chart_bound {K : Type*} [Field K] [Height.AdmissibleAbsValues K]
    {ι : Type*} [Finite ι] {N : ℕ} {p : ι → MvPolynomial ι K}
    (hp : ∀ i, (p i).IsHomogeneous N) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (x y : Projectivization K (ι → K)) (a : ι → K)
      (ha : a ≠ 0) (hy : (fun i => MvPolynomial.eval a (p i)) ≠ 0),
      x = Projectivization.mk K a ha →
      y = Projectivization.mk K (fun i => MvPolynomial.eval a (p i)) hy →
      y.logHeight ≤ A * (x.logHeight + 1) := by
  obtain ⟨C, bound⟩ := Height.logHeight_eval_le' hp
  refine ⟨max 1 (max C (N : ℝ)), le_max_left _ _, ?_⟩
  intro x y a ha hy input output
  rw [input, output, Projectivization.logHeight_mk ha, Projectivization.logHeight_mk hy]
  refine (bound a).trans ?_
  rw [add_comm C, mul_add, mul_one]
  exact add_le_add
    (mul_le_mul_of_nonneg_right ((le_max_right C (N : ℝ)).trans (le_max_right 1 _))
      (Height.logHeight_nonneg a))
    ((le_max_left C (N : ℝ)).trans (le_max_right 1 _))

end Q476.Growth
