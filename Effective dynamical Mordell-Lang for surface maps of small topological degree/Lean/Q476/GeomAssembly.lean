import Mathlib
import Q476.GeomBridge
import Q476.GeomHilbert
import Q476.GeomRatio
import Q476.GrowthArithmetic

/-!
# From the integer test to sections and the real growth gap

The input test is the predicate verified by `GeomRatio.firstStep`.
The geometric data in this file are the projection formula pairings,
the two eventual Hilbert equalities, and the one-step loss provided by
`GeomHilbert.restriction_loss` applied to the restriction maps.
-/

namespace Q476.GeomAssembly

theorem positive_dimension_of_integer_test
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (pairing : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (symm : ∀ x y, pairing x y = pairing y x)
    (H₀ H₁ H₂ : V) (b Hsq d₁ d₂ : ℕ) (hb : 1 ≤ b)
    (search : 4 * (4 * b + 2) * d₁ + (6 * b + 5) * Hsq < 2 * d₂)
    (p00 : pairing H₀ H₀ = Hsq)
    (p11 : pairing H₁ H₁ = (b : ℝ) * Hsq)
    (p22 : pairing H₂ H₂ = (b : ℝ) ^ 2 * Hsq)
    (p01 : pairing H₀ H₁ = d₁)
    (p02 : pairing H₀ H₂ = d₂)
    (p12 : pairing H₁ H₂ = (b : ℝ) * d₁)
    (surface : ℕ → ℕ → ℕ) (divisor : ℕ → ℕ)
    (step : ∀ m j, surface m j ≤ surface m (j+1) + divisor m)
    (surfaceLinear surfaceConstant divisorConstant : ℝ)
    (hilbert : ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      (surface m 0 : ℝ) =
        pairing ((b : ℝ) • H₀ + H₁ + H₂) ((b : ℝ) • H₀ + H₁ + H₂) / 2 *
          (m : ℝ) ^ 2 + surfaceLinear * m + surfaceConstant ∧
      (divisor m : ℝ) =
        pairing ((b : ℝ) • H₀ + H₁ + H₂) H₁ * m + divisorConstant) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → 0 < surface m (m * (4 * b + 2 + 1)) := by
  refine GeomHilbert.eventually_positive_dimension surface divisor (4 * b + 2)
    _ surfaceLinear surfaceConstant _ divisorConstant step hilbert ?_
  push_cast
  have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b from hb)
  exact GeomBridge.positive_coefficient pairing symm H₀ H₁ H₂ b
    (4 * (b : ℝ) + 2) Hsq d₁ d₂ p00 p11 p22 p01 p02 p12 hb'
    (GeomRatio.real_test_of_nat b Hsq d₁ d₂ search)

/-- The search for L may stop no later than D+1. -/
theorem explicit_growth_gap (b D : ℕ) (hb : 1 ≤ b) :
    ((b ^ (D+1) * D + 1 : ℕ) : ℝ) + 1 ≤ (2 * (b : ℝ)) ^ (D+1) :=
  Growth.growth_gap_cast
    (Growth.growth_gap_of_degree hb (GeomBridge.sufficient_length D))

end Q476.GeomAssembly
