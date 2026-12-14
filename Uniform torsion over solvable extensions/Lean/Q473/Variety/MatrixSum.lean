import Q473.Main.Fixed

namespace Q473.Variety

/-- The action of integral matrices on a real torus respects matrix multiplication. -/
theorem integral_matrix_sum_mul {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℤ)
    (x : Fin d → Additive Circle) (i : Fin d) :
    (∑ j, (M * N) i j • x j) = ∑ j, M i j • (∑ k, N j k • x k) := by
  simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]

end Q473.Variety
