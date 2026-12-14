import Q476.AlgoAbsoluteRound
import Q476.GrowthRationalData
import Q476.AlgoCode

/-! A scalar height algorithm for a field given by a rational basis. -/

namespace Q476.Algo.Absolute

open Growth

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K]

private def affinePoint (x : K) : NormalPoint K 2 :=
  decode ⟨![x, 1], by simp⟩

private theorem affinePoint_height (x : K) :
    normalHeight (affinePoint x) = Height.logHeight₁ x / (Height.totalWeight K : ℝ) := by
  rw [affinePoint, normalHeight_decode, GeomPlaces.normalizedHeight,
    Height.logHeight₁_eq_logHeight]

private def scalarInput (t : RationalTable K) (x : K) : ProjectiveInput K 2 :=
  t.fieldData.input (affinePoint x) [] (by simp) [] [] 1 0 1 1 le_rfl one_pos one_pos

def fieldCode (t : RationalTable K) (x : K) : ℕ :=
  let a := scalarInput t x
  let interval := a.interval (affinePoint x)
  let halting := (a.enclosure (affinePoint x)).halting
    (Real.one_le_exp_iff.mpr (mul_nonneg (Nat.cast_nonneg _) (normalHeight_nonneg _)))
  rounded (heightCode interval halting) a.rank

theorem fieldCode_spec (t : RationalTable K) (x : K) :
    Height.logHeight₁ x / (Height.totalWeight K : ℝ) ≤ (fieldCode t x : ℝ) ∧
    (fieldCode t x : ℝ) ≤ Height.logHeight₁ x / (Height.totalWeight K : ℝ) + 4 := by
  rw [← affinePoint_height]
  let a := scalarInput t x
  let interval := a.interval (affinePoint x)
  have halting := (a.enclosure (affinePoint x)).halting
    (Real.one_le_exp_iff.mpr (mul_nonneg (Nat.cast_nonneg _) (normalHeight_nonneg _)))
  obtain ⟨dyadicLow, dyadicHigh⟩ := heightCode_spec interval halting a.rank
    (normalHeight (affinePoint x)) (normalHeight_nonneg _) (a.enclosure _)
  obtain ⟨roundLow, roundHigh⟩ := rounded_bounds (heightCode interval halting) a.rank
    a.positive_rank
  have degree : (1 : ℝ) ≤ a.rank := by
    exact_mod_cast (show 1 ≤ a.rank from a.positive_rank)
  have positive : (0 : ℝ) < a.rank := zero_lt_one.trans_le degree
  constructor
  · refine le_trans ?_ roundLow
    rw [le_div_iff₀ positive, mul_comm]
    exact dyadicLow
  · refine roundHigh.trans ?_
    rw [← le_sub_iff_add_le, div_le_iff₀ positive]
    linarith only [dyadicHigh, degree]

end Q476.Algo.Absolute
