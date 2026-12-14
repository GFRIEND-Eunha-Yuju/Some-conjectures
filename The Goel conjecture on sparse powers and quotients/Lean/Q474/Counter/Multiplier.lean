import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The unmerged-coefficient counterexample in Section 6, over ℚ with S = {2}. -/

namespace Q474.Counter

/-- Membership in ℤ[1/2], by clearing a power of two. -/
def Dyadic (x : ℚ) : Prop :=
  ∃ j : ℕ, ∃ z : ℤ, x * 2 ^ j = (z : ℚ)

def numerator (_ : ℕ) : ℚ := 1

def denominator (n : ℕ) : ℚ := 1 + ((n : ℚ) - 1) * (-1 : ℚ) ^ n

/-- The two original coefficients, before passing to the even class. -/
def originalCoefficient (second : Bool) (n : ℕ) : ℚ :=
  if second then (n : ℚ) - 1 else 1

theorem roots_same_modulus (v : AbsoluteValue ℚ ℝ) :
    v (1 : ℚ) = v (-1 : ℚ) := by
  exact (v.map_neg 1).symm

theorem denominator_even (m : ℕ) : denominator (2 * m) = (2 : ℚ) * m := by
  unfold denominator
  rw [pow_mul]
  push_cast
  norm_num

theorem denominator_zero : denominator 0 = 0 := by
  norm_num [denominator]

/-- Every positive power of two is an S-integral hit in the even class. -/
theorem dyadic_hit (j : ℕ) :
    Even (2 ^ (j + 1) : ℕ) ∧ denominator (2 ^ (j + 1)) ≠ 0 ∧
    Dyadic (numerator (2 ^ (j + 1)) / denominator (2 ^ (j + 1))) := by
  have he : (2 : ℕ) ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, mul_comm]
  rw [he, denominator_even]
  refine ⟨⟨2 ^ j, by rw [two_mul]⟩, by positivity, j + 1, 1, ?_⟩
  simp only [numerator, Int.cast_one, Nat.cast_pow, Nat.cast_ofNat]
  rw [pow_succ, mul_comm ((2 : ℚ) ^ j), div_mul_cancel₀ _ (by positivity)]

theorem unbounded_dyadic_hits (N : ℕ) :
    ∃ n : ℕ, N < n ∧ Even n ∧ denominator n ≠ 0 ∧
      Dyadic (numerator n / denominator n) := by
  refine ⟨2 ^ (N + 1), ?_, dyadic_hit N⟩
  exact lt_trans (Nat.lt_succ_self N) (Nat.lt_two_pow_self (n := N + 1))

/-- Failure already at zero, for either unmerged coefficient and every exponent. -/
theorem original_multiplier_fails (second : Bool) (M : ℕ) (H : ℕ → ℚ) :
    ¬ ∀ m : ℕ, originalCoefficient second (2 * m) ^ M * numerator (2 * m) =
      denominator (2 * m) * H m := by
  intro h
  have hzero := h 0
  have hc : originalCoefficient second 0 ≠ 0 := by
    cases second <;> norm_num [originalCoefficient]
  apply pow_ne_zero M hc
  simpa only [Nat.mul_zero, numerator, mul_one, denominator_zero, zero_mul] using hzero

/-- The merged monic content m gives the constant quotient 1/2, including m = 0. -/
theorem merged_multiplier_works (m : ℕ) :
    (m : ℚ) * numerator (2 * m) = denominator (2 * m) * (1 / 2) := by
  rw [denominator_even]
  unfold numerator
  ring

end Q474.Counter
