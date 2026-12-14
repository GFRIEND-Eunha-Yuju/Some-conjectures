import Mathlib

namespace Q473.Height

variable {k : Type*} [Field k]

/-- Clear the Jacobian denominator in the local estimate for a regular ratio. -/
theorem le_pow_of_ratio (abv : k →*₀ ℝ) {x y : k} {G C : ℝ} {m : ℕ}
    (hx : G = abv x) (hy : 0 < abv y) (hratio : abv (x / y ^ m) ≤ C) :
    G ≤ C * (abv y) ^ m := by
  have hne : y ≠ 0 := by
    intro h
    rw [h, map_zero] at hy
    exact (lt_irrefl _ hy)
  calc
    G = abv x := hx
    _ = abv (x / y ^ m) * (abv y) ^ m := by
      rw [← map_pow, ← map_mul, div_mul_cancel₀ _ (pow_ne_zero m hne)]
    _ ≤ C * (abv y) ^ m := mul_le_mul_of_nonneg_right hratio (pow_pos hy m).le

/-- The same bound for the maximum over the homogeneous coordinates. -/
theorem max_le_pow_of_ratios {ι : Type*} (abv : k →*₀ ℝ)
    (coordinates : ι → k) (indices : Finset ι) (hne : indices.Nonempty)
    {y : k} {C : ℝ} {m : ℕ} (hy : 0 < abv y)
    (hratio : ∀ j ∈ indices, abv (coordinates j / y ^ m) ≤ C) :
    indices.sup' hne (fun j => abv (coordinates j)) ≤ C * (abv y) ^ m := by
  apply Finset.sup'_le
  intro j hj
  exact le_pow_of_ratio abv rfl hy (hratio j hj)

end Q473.Height
