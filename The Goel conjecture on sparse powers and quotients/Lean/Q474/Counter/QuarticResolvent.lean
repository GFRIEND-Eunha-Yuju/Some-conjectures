import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The cubic resolvent of the polynomial X⁴ + X + 1. -/

namespace Q474.Counter

/-- The roots need not be ordered or assumed distinct. The second and third
elementary symmetric functions determine the two factors of the square below. -/
theorem quartic_resolvent {K : Type*} [Field K] [CharZero K] (a b c d : K)
    (h : ∀ x : K, (x - a) * (x - b) * (x - c) * (x - d) = x ^ 4 + x + 1) :
    (a * b + c * d) ^ 3 - 4 * (a * b + c * d) - 1 = 0 := by
  have hsum : a + b + c + d = 0 := by
    apply mul_left_cancel₀ (show (6 : K) ≠ 0 by norm_num)
    linear_combination h (-1) - 3 * h 0 + 3 * h 1 - h 2
  have hpair : a * b + c * d = (a + b) ^ 2 := by
    apply mul_left_cancel₀ (show (2 : K) ≠ 0 by norm_num)
    linear_combination h (-1) - 2 * h 0 + h 1 - 2 * (a + b) * hsum
  have htriple : (a + b) * (c * d - a * b) = -1 := by
    apply mul_left_cancel₀ (show (2 : K) ≠ 0 by norm_num)
    linear_combination h (-1) - h 1 - 2 * (1 + a * b) * hsum
  have hprod : a * b * c * d = 1 := by linear_combination h 0
  calc
    _ = (a * b + c * d) * (c * d - a * b) ^ 2 - 1 := by
      linear_combination 4 * (a * b + c * d) * hprod
    _ = ((a + b) * (c * d - a * b)) ^ 2 - 1 := by rw [mul_pow, hpair]
    _ = 0 := by rw [htriple]; ring

/-- The homogeneous cubic has no projective point modulo three. -/
private theorem resolvent_mod_three : ∀ m n : ZMod 3,
    m ^ 3 - 4 * m * n ^ 2 - n ^ 3 = 0 → m = 0 ∧ n = 0 := by decide

theorem quartic_resolvent_no_rat_root (q : ℚ) : q ^ 3 - 4 * q - 1 ≠ 0 := by
  intro h
  have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hnum : (q.num : ℚ) = q * q.den := (div_eq_iff hden).mp (Rat.num_div_den q)
  have hrat : (q.num : ℚ) ^ 3 - 4 * (q.num : ℚ) * (q.den : ℚ) ^ 2 - (q.den : ℚ) ^ 3 = 0 := by
    rw [hnum]
    linear_combination (q.den : ℚ) ^ 3 * h
  have hint : q.num ^ 3 - 4 * q.num * (q.den : ℤ) ^ 2 - (q.den : ℤ) ^ 3 = 0 := by
    exact_mod_cast hrat
  have hmod := congrArg (fun z : ℤ => (z : ZMod 3)) hint
  push_cast at hmod
  obtain ⟨hm, hn⟩ := resolvent_mod_three q.num q.den hmod
  have hm' : 3 ∣ q.num.natAbs := by
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd q.num 3).mp hm
    rw [hk, Int.natAbs_mul]
    exact dvd_mul_right 3 _
  have hn' := (ZMod.natCast_eq_zero_iff q.den 3).mp hn
  have hcommon := Nat.dvd_gcd hm' hn'
  rw [q.reduced.gcd_eq_one] at hcommon
  exact (by decide : ¬ (3 : ℕ) ∣ 1) hcommon

end Q474.Counter
