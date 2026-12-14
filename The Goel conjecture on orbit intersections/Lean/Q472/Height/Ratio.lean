import Mathlib

/-!
Section 3 of Q472. Two same-side terms in a minimal zero subsum have
nonzero coefficients and roots, so we work in the multiplicative group.
The height laws and the bound for the quotient of the terms are external
inputs. Removing the two coefficients costs at most their heights.
-/

namespace Q472.Height.Ratio

variable {G : Type*} [CommGroup G]

theorem ratio_pow_eq (x y p q : G) (n : ℕ) :
    (x / y) ^ n = ((p * x ^ n) / (q * y ^ n)) * p⁻¹ * q := by
  rw [div_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev,
    mul_assoc p, mul_comm _ p⁻¹, ← mul_assoc p⁻¹ p, inv_mul_cancel, one_mul,
    mul_assoc (x ^ n), mul_assoc ((y ^ n)⁻¹), inv_mul_cancel, mul_one]

theorem ratio_bound (h : G → ℝ)
    (hmul : ∀ x y, h (x * y) ≤ h x + h y)
    (hinv : ∀ x, h x⁻¹ = h x)
    (hpow : ∀ x (k : ℕ), h (x ^ k) = (k : ℝ) * h x)
    (x y p q : G) (n : ℕ) :
    (n : ℝ) * h (x / y) ≤ h ((p * x ^ n) / (q * y ^ n)) + h p + h q := by
  calc
    (n : ℝ) * h (x / y) = h ((x / y) ^ n) := (hpow _ _).symm
    _ = h (((p * x ^ n) / (q * y ^ n)) * p⁻¹ * q) :=
      congrArg h (ratio_pow_eq x y p q n)
    _ ≤ h (((p * x ^ n) / (q * y ^ n)) * p⁻¹) + h q := hmul _ _
    _ ≤ h ((p * x ^ n) / (q * y ^ n)) + h p⁻¹ + h q :=
      add_le_add (hmul _ _) le_rfl
    _ = h ((p * x ^ n) / (q * y ^ n)) + h p + h q := by rw [hinv p]

end Q472.Height.Ratio
