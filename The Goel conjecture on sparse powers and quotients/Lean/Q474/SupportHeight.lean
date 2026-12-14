import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
import Mathlib.Tactic.Linarith

open OAI.NumberTheory.Transcendence.Arith
namespace Q474
variable {K ι : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] [Finite ι]

theorem ratio_bound (x : ι → K) (i j : ι) (hj : x j ≠ 0) :
    height (x i / x j) ≤ projectiveHeight x := by
  rw [← affineHeight_ratios (Set.finite_range x) hj]
  exact height_le_affineHeight (Set.finite_range (fun k => x k / x j)) i

theorem mixed_ratio_bound (x : ι → K) (i j : ι) (hj : x j ≠ 0)
    (u t : K) (ht : t ≠ 0) (m : ℕ) (a b : ℕ)
    (he : x i / x j = (t ^ a / t ^ b) * u ^ m) :
    (m : ℝ) * height u - ((a : ℝ) + b) * height t ≤ projectiveHeight x := by
  have h := ratio_bound x i j hj
  rw [he] at h
  have hd := height_div_le ((t ^ a / t ^ b) * u ^ m) (t ^ a / t ^ b)
  have hn : t ^ a / t ^ b ≠ 0 := div_ne_zero (pow_ne_zero a ht) (pow_ne_zero b ht)
  rw [mul_div_cancel_left₀ _ hn, height_pow] at hd
  have ht' := height_div_le (t ^ a) (t ^ b)
  rw [height_pow, height_pow] at ht'
  linarith only [h,hd,ht']

theorem pure_ratio_bound (x : ι → K) (i j : ι) (hj : x j ≠ 0)
    (u : K) (m : ℕ) (he : x i / x j = u ^ m) :
    (m : ℝ) * height u ≤ projectiveHeight x := by
  have h := ratio_bound x i j hj
  rwa [he, height_pow] at h

end Q474
