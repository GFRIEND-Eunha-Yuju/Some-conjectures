import Mathlib

namespace Q478.Twelve

theorem diff_case (a b : ℤ) (h : (2 : ℚ) ^ a - 2 ^ b = 1) :
    (2 : ℚ) ^ a = 2 := by
  have mono : Monotone (fun n : ℤ => (2 : ℚ) ^ n) := by
    intro m n hmn
    exact zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hmn
  have ha : 0 < a := by
    by_contra! ha
    have hle : (2 : ℚ) ^ a ≤ 2 ^ (0 : ℤ) := mono ha
    rw [zpow_zero] at hle
    have hp : 0 < (2 : ℚ) ^ b := by positivity
    linarith
  have hab : b < a := by
    by_contra! hab
    have hle : (2 : ℚ) ^ a ≤ 2 ^ b := mono hab
    linarith
  have lower : (2 : ℚ) ^ (1 : ℤ) ≤ 2 ^ a := mono (by omega)
  have gap : (2 : ℚ) ^ (b + 1) ≤ 2 ^ a := mono (by omega)
  rw [zpow_one] at lower
  rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one] at gap
  linarith

end Q478.Twelve
