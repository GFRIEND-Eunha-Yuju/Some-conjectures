import Mathlib

namespace Walsh

noncomputable def D (N : ℕ) (f : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, (n : ℝ) * f n * x ^ n

noncomputable def S (N : ℕ) (f : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, f n * x ^ n

end Walsh
