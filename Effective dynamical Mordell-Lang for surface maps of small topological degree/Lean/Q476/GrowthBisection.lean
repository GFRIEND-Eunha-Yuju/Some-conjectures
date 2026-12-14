import Mathlib
import Q476.AlgoInterval
import Q476.GrowthRationalEval

namespace Q476.Growth

open Filter
open scoped Topology

/-- The coefficients are ordered from the constant term upwards. -/
structure RealCode where
  coeff : List ℚ
  lower : ℚ
  upper : ℚ

namespace RealCode

def test (c : RealCode) (q : ℚ) : Bool :=
  decide (horner c.coeff q ≤ 0)

/-- The sign test only needs to be correct inside the isolating interval. -/
def Represents (c : RealCode) (x : ℝ) : Prop :=
  (c.lower : ℝ) ≤ x ∧ x ≤ (c.upper : ℝ) ∧
  ∀ q : ℚ, c.lower ≤ q → q ≤ c.upper → (c.test q = true ↔ (q : ℝ) ≤ x)

def bisect (c : RealCode) : RealCode :=
  let mid := (c.lower + c.upper) / 2
  if c.test mid = true then { c with lower := mid } else { c with upper := mid }

def approximation (c : RealCode) : ℕ → RealCode
  | 0 => c
  | n + 1 => (approximation c n).bisect

def interval (c : RealCode) : Algo.RatInterval :=
  ⟨fun n => (c.approximation n).lower, fun n => (c.approximation n).upper⟩

variable {c : RealCode} {x : ℝ}

theorem Represents.bisect (h : c.Represents x) : c.bisect.Represents x := by
  have ordered : c.lower ≤ c.upper := by exact_mod_cast h.1.trans h.2.1
  have left : c.lower ≤ (c.lower + c.upper) / 2 := by linarith only [ordered]
  have right : (c.lower + c.upper) / 2 ≤ c.upper := by linarith only [ordered]
  have compare := h.2.2 _ left right
  simp only [RealCode.bisect]
  split
  · rename_i yes
    refine ⟨compare.mp yes, h.2.1, ?_⟩
    intro q hq hq'
    exact h.2.2 q (left.trans hq) hq'
  · rename_i no
    refine ⟨h.1, le_of_not_ge (mt compare.mpr no), ?_⟩
    intro q hq hq'
    exact h.2.2 q hq (hq'.trans right)

theorem Represents.approximation (h : c.Represents x) (n : ℕ) :
    (c.approximation n).Represents x := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.bisect

theorem bisect_width (c : RealCode) :
    (c.bisect.upper : ℝ) - c.bisect.lower = ((c.upper : ℝ) - c.lower) * (1 / 2) := by
  have twice : 2 * (c.bisect.upper - c.bisect.lower) = c.upper - c.lower := by
    simp only [bisect]
    split
    · change 2 * (c.upper - (c.lower + c.upper) / 2) = c.upper - c.lower
      ring
    · change 2 * ((c.lower + c.upper) / 2 - c.lower) = c.upper - c.lower
      ring
  have cast : 2 * ((c.bisect.upper : ℝ) - c.bisect.lower) = (c.upper : ℝ) - c.lower := by
    exact_mod_cast twice
  linarith only [cast]

theorem interval_width (c : RealCode) (n : ℕ) :
    (c.interval.upper n : ℝ) - c.interval.lower n =
      ((c.upper : ℝ) - c.lower) * (1 / 2 : ℝ) ^ n := by
  change ((c.approximation n).upper : ℝ) - (c.approximation n).lower = _
  induction n with
  | zero => rw [approximation, pow_zero, mul_one]
  | succ n ih => rw [approximation, bisect_width, ih, pow_succ, mul_assoc]

theorem encloses (h : c.Represents x) : c.interval.Encloses x := by
  constructor
  · intro n
    exact ⟨(h.approximation n).1, (h.approximation n).2.1⟩
  · have geometric : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have fixed : Tendsto (fun _ : ℕ => (c.upper : ℝ) - c.lower) atTop
        (𝓝 ((c.upper : ℝ) - c.lower)) := tendsto_const_nhds
    simpa only [interval_width, mul_zero] using fixed.mul geometric

end RealCode
end Q476.Growth
