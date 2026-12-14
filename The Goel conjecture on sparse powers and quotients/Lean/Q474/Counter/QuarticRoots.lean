import Q474.Counter.QuarticPower
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Identify the integer computation with the power sums over a splitting field. -/

namespace Q474.Counter

theorem quartic_cast_unique {K : Type*} [CommRing K] (u : ℕ → K)
    (h0 : u 0 = 4) (h1 : u 1 = 0) (h2 : u 2 = 0) (h3 : u 3 = -3)
    (step : ∀ n, u (n + 4) = -u (n + 1) - u n) (n : ℕ) :
    (quarticTerm n : K) = u n := by
  have hs : (quarticTerm n : K) = u n ∧
      (quarticTerm (n + 1) : K) = u (n + 1) ∧
      (quarticTerm (n + 2) : K) = u (n + 2) ∧
      (quarticTerm (n + 3) : K) = u (n + 3) := by
    induction n with
    | zero =>
      change ((4 : ℤ) : K) = u 0 ∧ ((0 : ℤ) : K) = u 1 ∧
        ((0 : ℤ) : K) = u 2 ∧ ((-3 : ℤ) : K) = u 3
      norm_num [h0, h1, h2, h3]
    | succ n ih =>
      refine ⟨ih.2.1, ih.2.2.1, ih.2.2.2, ?_⟩
      change (quarticTerm (n + 4) : K) = u (n + 4)
      rw [quartic_step, Int.cast_sub, Int.cast_neg, ih.2.1, ih.1, step n]
  exact hs.1

/-- Four evaluations of the factorization recover the first three symmetric
    functions, so no ordering or distinctness assumptions on the roots are needed. -/
theorem quartic_power_sum {K : Type*} [Field K] [CharZero K] (a b c d : K)
    (factor : ∀ x : K, (x - a) * (x - b) * (x - c) * (x - d) = x ^ 4 + x + 1)
    (n : ℕ) :
    (quarticTerm n : K) = a ^ n + b ^ n + c ^ n + d ^ n := by
  have hsum : a + b + c + d = 0 := by
    apply mul_left_cancel₀ (show (6 : K) ≠ 0 by norm_num)
    linear_combination factor (-1) - 3 * factor 0 + 3 * factor 1 - factor 2
  have hpair : a * b + a * c + a * d + b * c + b * d + c * d = 0 := by
    apply mul_left_cancel₀ (show (2 : K) ≠ 0 by norm_num)
    linear_combination factor (-1) - 2 * factor 0 + factor 1
  have htriple : a * b * c + a * b * d + a * c * d + b * c * d = -1 := by
    apply mul_left_cancel₀ (show (2 : K) ≠ 0 by norm_num)
    linear_combination factor (-1) - factor 1 - 2 * hsum
  have hstep (x : K) (hx : x ^ 4 + x + 1 = 0) (m : ℕ) :
      x ^ (m + 4) = -x ^ (m + 1) - x ^ m := by
    rw [pow_add, pow_succ x m]
    linear_combination x ^ m * hx
  have ha : a ^ 4 + a + 1 = 0 := by simpa using (factor a).symm
  have hb : b ^ 4 + b + 1 = 0 := by simpa using (factor b).symm
  have hc : c ^ 4 + c + 1 = 0 := by simpa using (factor c).symm
  have hd : d ^ 4 + d + 1 = 0 := by simpa using (factor d).symm
  refine quartic_cast_unique (fun m => a ^ m + b ^ m + c ^ m + d ^ m) ?_ ?_ ?_ ?_ ?_ n
  · norm_num
  · simpa using hsum
  · linear_combination (a + b + c + d) * hsum - 2 * hpair
  · linear_combination
      ((a + b + c + d) ^ 2 - 3 * (a * b + a * c + a * d + b * c + b * d + c * d)) *
        hsum + 3 * htriple
  · intro m
    rw [hstep a ha m, hstep b hb m, hstep c hc m, hstep d hd m]
    ring

end Q474.Counter
