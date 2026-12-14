import Mathlib

/-!
Section 3 of Q472, elimination of the Jordan coefficients in one matched pair.
The input vectors are evaluations of the two vector polynomials. The linear
forms and their normalizations are supplied by the coefficient construction.
-/

namespace Q472.Linear.Projection

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {a b : K} {x y : V}

/-- Separate the scalar equation from the vector equation for a matched pair. -/
theorem smul_eq_iff (L : V →ₗ[K] K) (hb : b ≠ 0) (hx : L x = 1) :
    a • x = b • y ↔ a = b * L y ∧ L y • x = y := by
  constructor
  · intro h
    have hL : a = b * L y := by
      simpa only [map_smul, smul_eq_mul, hx, mul_one] using congrArg L h
    refine ⟨hL, ?_⟩
    rw [hL, mul_smul] at h
    simpa only [inv_smul_smul₀ hb] using congrArg (fun z : V => b⁻¹ • z) h
  · rintro ⟨hL, hxy⟩
    rw [hL, mul_smul, hxy]

/-- The two cross evaluations are reciprocal at every solution. -/
theorem cross_mul_eq_one (L M : V →ₗ[K] K) (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : L x = 1) (hy : M y = 1) (h : a • x = b • y) :
    L y * M x = 1 := by
  have hL := ((smul_eq_iff L hb hx).mp h).1
  have hM := ((smul_eq_iff M ha hy).mp h.symm).1
  apply mul_left_cancel₀ hb
  rw [← mul_assoc, ← hL, ← hM, mul_one]

end Q472.Linear.Projection
