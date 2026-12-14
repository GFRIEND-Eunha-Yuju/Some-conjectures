import Mathlib

/-! Changing frames for a twisted section modulo the local equation of a
hyperplane. Membership is tested in a subring of the ambient function field. -/

namespace Q473.Height

variable {F : Type} [Field F] (R : Subring F) (d : ℕ)

/-- Transfer a regular coefficient from the frame h to the frame g. -/
theorem twist_regular (a h g : F) (hg : g ≠ 0) (ha : a ∈ R) (hu : h / g ∈ R) :
    a * h ^ d / g ^ d ∈ R := by
  have e : a * h ^ d / g ^ d = a * (h / g) ^ d := by
    rw [div_eq_iff (pow_ne_zero d hg), mul_assoc, ← mul_pow, div_mul_cancel₀ _ hg]
  rw [e]
  exact R.mul_mem ha (R.pow_mem hu d)

private theorem change_equation {a h g : F} (hh : h ≠ 0)
    (he : a * h ∈ R) (hu : g / h ∈ R) : a * g ∈ R := by
  have hmem := R.mul_mem he hu
  rwa [mul_assoc, mul_comm h (g / h), div_mul_cancel₀ _ hh] at hmem

/-- Coefficients agreeing modulo the equation in frame h still agree
after both have been expressed in frame g. -/
theorem twist_difference (a b h t g : F) (hh : h ≠ 0) (ht : t ≠ 0) (hg : g ≠ 0)
    (he : (b - a * (h / t) ^ d) * h ∈ R) (h₁ : g / h ∈ R) (h₂ : t / g ∈ R) :
    (b * t ^ d - a * h ^ d) / g ^ d * g ∈ R := by
  have hmem := twist_regular R d _ t g hg (change_equation R hh he h₁) h₂
  rwa [mul_right_comm _ g (t ^ d), ← div_mul_eq_mul_div, sub_mul,
    mul_assoc a, div_pow, div_mul_cancel₀ _ (pow_ne_zero d ht)] at hmem

/-- Vanishing modulo the equation in frame g implies vanishing in frame h. -/
theorem twist_zero (a h g : F) (hh : h ≠ 0) (hg : g ≠ 0)
    (he : a * h ^ d / g ^ d * g ∈ R) (h₁ : g / h ∈ R) (h₂ : h / g ∈ R) :
    a * h ∈ R := by
  have hmem := twist_regular R d _ g h hh (change_equation R hg he h₂) h₁
  rwa [mul_right_comm _ h (g ^ d), div_mul_cancel₀ _ (pow_ne_zero d hg),
    ← div_mul_eq_mul_div, mul_div_cancel_right₀ _ (pow_ne_zero d hh)] at hmem

end Q473.Height
