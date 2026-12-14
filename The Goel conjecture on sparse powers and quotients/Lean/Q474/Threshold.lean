import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace Q474

/-- Integer-only threshold, using scaled integral bounds for the constants.
The lower bound for the linear slope is scaled to at least one. -/
def cutoff (b c : ℕ) : ℕ := max ((4*b)^2) (2*c)

theorem log_le_twice_sqrt (x : ℝ) (hx : 0 < x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx)
  rw [Real.log_sqrt hx.le] at h
  linarith

theorem cutoff_spec (b c n : ℕ) (hn : cutoff b c < n) :
    (b : ℝ) * Real.log n + c < (n : ℝ) := by
  obtain ⟨hb,hc⟩ := max_lt_iff.mp hn
  have hb' : (4 * (b : ℝ))^2 < (n : ℝ) := by exact_mod_cast hb
  have hc' : 2 * (c : ℝ) < (n : ℝ) := by exact_mod_cast hc
  have hpos : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hc'
  have hs := Real.sq_sqrt hpos.le
  have hroot : 4 * (b : ℝ) < Real.sqrt n := by
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  have h := mul_le_mul_of_nonneg_left (log_le_twice_sqrt n hpos) (Nat.cast_nonneg (α := ℝ) b)
  nlinarith [mul_le_mul_of_nonneg_right hroot.le (Real.sqrt_nonneg (n : ℝ))]

theorem scaled_cutoff (b c n : ℕ) (hn : cutoff b c < n)
    (slope logCost fixedCost scale : ℝ)
    (hscale : 0 < scale) (hslope : 1 ≤ scale * slope)
    (hb : scale * logCost ≤ b) (hc : scale * fixedCost ≤ c) :
    logCost * Real.log n + fixedCost < slope * n := by
  have hn' : 1 ≤ (n : ℝ) := by
    have h : 1 ≤ n := by omega
    exact_mod_cast h
  apply lt_of_mul_lt_mul_left _ hscale.le
  linarith only [cutoff_spec b c n hn, hc,
    mul_le_mul_of_nonneg_right hb (Real.log_nonneg hn'),
    mul_le_mul_of_nonneg_right hslope (Nat.cast_nonneg (α := ℝ) n)]

end Q474
