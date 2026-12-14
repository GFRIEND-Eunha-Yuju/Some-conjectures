import Mathlib

namespace Q476.Growth

/-- On the affine chart where the j-th coordinate is one, each coordinate
has logarithmic height at most the projective height of the tuple. -/
theorem coordinate_height_le {K ι : Type*} [Field K] [NumberField K] [Finite ι]
    {x : ι → K} {j : ι} (hj : x j = 1) (i : ι) :
    Height.logHeight₁ (x i) ≤ Height.logHeight x := by
  have pair : x ∘ ![i, j] = ![x i, 1] := by
    funext k
    fin_cases k <;> simp [hj]
  rw [Height.logHeight₁_eq_logHeight, ← pair]
  exact Height.logHeight_comp_le ![i, j] x

end Q476.Growth
