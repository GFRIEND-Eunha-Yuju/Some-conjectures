import Mathlib

namespace Q478.Twelve

theorem sum_case (a b : ℤ) (h : (2 : ℚ) ^ a + 2 ^ b = 1) :
    (2 : ℚ) ^ a = 1 / 2 := by
  have bound (n : ℤ) (hn : (2 : ℚ) ^ n < 1) : (2 : ℚ) ^ n ≤ 1 / 2 := by
    have neg : n < 0 := by
      by_contra! hnonneg
      have hle : (2 : ℚ) ^ (0 : ℤ) ≤ 2 ^ n :=
        zpow_right_mono₀ (by norm_num : (1 : ℚ) ≤ 2) hnonneg
      rw [zpow_zero] at hle
      exact (not_lt_of_ge hle) hn
    calc
      (2 : ℚ) ^ n ≤ 2 ^ (-1 : ℤ) :=
        zpow_right_mono₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega)
      _ = 1 / 2 := by norm_num
  have ha := bound a (by linarith [show 0 < (2 : ℚ) ^ b by positivity])
  have hb := bound b (by linarith [show 0 < (2 : ℚ) ^ a by positivity])
  linarith

end Q478.Twelve
