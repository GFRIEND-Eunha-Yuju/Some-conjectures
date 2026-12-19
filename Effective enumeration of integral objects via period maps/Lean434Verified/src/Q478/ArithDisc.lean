import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

namespace Q478.Arith

/-- The integer supplied to the prescribed-constant solver. -/
def prescribedConstant (disc : ℤ) : ℤ := -1 - |disc|

theorem disc_strict (disc : ℤ) (degree : ℕ) (hd : disc ≠ 0) (hn : 0 < degree) :
    Real.log |(disc : ℝ)| / degree + (prescribedConstant disc : ℝ) < 0 := by
  have hp : 0 < |(disc : ℝ)| := abs_pos.mpr (by exact_mod_cast hd)
  have hdeg : (1 : ℝ) ≤ degree := by exact_mod_cast (show 1 ≤ degree from hn)
  have hlog : Real.log |(disc : ℝ)| / degree ≤ |(disc : ℝ)| := by
    apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hdeg)).2
    exact (Real.log_le_sub_one_of_pos hp).trans
      ((sub_le_self _ zero_le_one).trans (le_mul_of_one_le_right hp.le hdeg))
  simp only [prescribedConstant, Int.cast_sub, Int.cast_neg, Int.cast_one, Int.cast_abs]
  linarith only [hlog]

theorem cancel_height (disc : ℤ) (degree : ℕ) (hd : disc ≠ 0) (hn : 0 < degree)
    (height : ℝ)
    (h : height ≤ Real.log |(disc : ℝ)| / degree + height + (prescribedConstant disc : ℝ)) :
    False := by
  linarith only [h, disc_strict disc degree hd hn]

end Q478.Arith
