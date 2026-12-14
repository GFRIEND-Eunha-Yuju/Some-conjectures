import Mathlib
import Q476.GeomHilbert
import Q476.GeomKernelRatio

/-!
# A dimension test for simultaneous divisibility in the triple graph ring

The gap in the leading terms implies a strict inequality for the actual
integer dimensions. This argument works with coordinate ring dimensions
directly, without the restriction and lifting of line bundle sections.
-/

namespace Q476.GeomKernelHilbert

/-- Natural-number subtraction in the dimension of a quotient is harmless
even if monotonicity of the dimensions has not yet been supplied. -/
theorem kernel_gap_of_cross {J V W : ℕ} (h : J * W < (J+1) * V) :
    J * (W - V) < V := by
  rw [add_mul, one_mul] at h
  rw [Nat.mul_sub]
  rcases le_total (J * V) (J * W) with hle | hle
  · omega
  · have hV : V ≠ 0 := by
      intro hz
      rw [hz, mul_zero, zero_add] at h
      exact Nat.not_lt_zero _ h
    omega

/-- Each dimension need only agree eventually with its quadratic polynomial.
The two linear coefficients and the two constant terms may have either sign. -/
theorem eventually_kernel_gap
    (V W : ℕ → ℕ) (J : ℕ)
    (leading increment vLinear vConstant wLinear wConstant : ℝ)
    (gap : (J : ℝ) * increment < leading)
    (hilbert : ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      (V m : ℝ) = leading * (m : ℝ) ^ 2 + vLinear * m + vConstant ∧
      (W m : ℝ) = (leading + increment) * (m : ℝ) ^ 2 + wLinear * m + wConstant) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → J * (W m - V m) < V m := by
  obtain ⟨N, hN⟩ := hilbert
  obtain ⟨cutoff, positive⟩ := GeomHilbert.eventually_positive_quadratic
    (leading - J * increment)
    (((J : ℝ) + 1) * vLinear - J * wLinear)
    (((J : ℝ) + 1) * vConstant - J * wConstant) (sub_pos.mpr gap)
  refine ⟨max N cutoff, ?_⟩
  intro m hm
  obtain ⟨hstart, hbound⟩ := max_le_iff.mp hm
  obtain ⟨hv, hw⟩ := hN m hstart
  have cross : (J : ℝ) * W m < ((J : ℝ) + 1) * V m := by
    rw [hv, hw]
    linarith only [positive m hbound]
  apply kernel_gap_of_cross
  exact_mod_cast cross

/-- The quadratic form evaluated in the direction (b,r,1). Its entries,
in upper triangular order, are S, d₁, d₂, bS, b d₁, and b²S. -/
noncomputable def graphQuadratic (b S d₁ d₂ r : ℝ) : ℝ :=
  (b ^ 2 * S + 2 * b * r * d₁ + 2 * b * d₂ +
    r ^ 2 * (b * S) + 2 * r * (b * d₁) + b ^ 2 * S) / 2

theorem kernel_gap_of_integer_test
    (V W : ℕ → ℕ) (b S J d₁ d₂ : ℕ) (hb : 1 ≤ b)
    (search : J * ((4*b+2+1) * (4*b+2+1+2) * S + 4 * (4*b+2+1) * d₁) <
      (2*b+1) * S + 4*d₁ + 2*d₂)
    (vLinear vConstant wLinear wConstant : ℝ)
    (hilbert : ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      (V m : ℝ) = graphQuadratic b S d₁ d₂ 1 * (m : ℝ) ^ 2 +
        vLinear * m + vConstant ∧
      (W m : ℝ) = graphQuadratic b S d₁ d₂ (1 + (4 * (b : ℝ) + 2 + 1)) *
        (m : ℝ) ^ 2 + wLinear * m + wConstant) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → J * (W m - V m) < V m := by
  refine eventually_kernel_gap V W J _ _ vLinear vConstant wLinear wConstant
    (GeomKernelRatio.real_test_of_nat b S J d₁ d₂ hb search) ?_
  obtain ⟨N, hN⟩ := hilbert
  refine ⟨N, ?_⟩
  intro m hm
  obtain ⟨hv, hw⟩ := hN m hm
  constructor
  · rw [hv]
    unfold graphQuadratic
    ring
  · rw [hw]
    unfold graphQuadratic
    ring

end Q476.GeomKernelHilbert
