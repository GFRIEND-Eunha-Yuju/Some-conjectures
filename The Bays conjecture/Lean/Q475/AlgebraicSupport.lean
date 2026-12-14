import Mathlib

namespace Q475

/-- Only independent algebraic bases occur in the exponential graph argument.
The polynomial argument and the individual exponent vectors are unrestricted. -/
def AlgebraicSupport : Prop :=
  ∀ {r : ℕ} (α : Fin r → ℂ), (∀ t, α t ≠ 0) →
    (∀ t, IsAlgebraic ℚ (α t)) →
    (∀ z : Fin r → ℤ, (∏ t, α t ^ z t) = 1 → ∀ t, z t = 0) →
    ∀ (I : Type) [Fintype I] (p : I → Polynomial ℂ),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℤ) (x : I → Fin r → ℤ),
      (∑ a, (p a).eval (d : ℂ) * ∏ t, α t ^ (x a t)) = 0 →
      (∀ R : Finset I, R.Nonempty → R ≠ Finset.univ →
        (∑ a ∈ R, (p a).eval (d : ℂ) * ∏ t, α t ^ (x a t)) ≠ 0) →
      ∀ v w, ‖x v - x w‖ ≤ C * Real.log (2 + ‖d‖)

end Q475
