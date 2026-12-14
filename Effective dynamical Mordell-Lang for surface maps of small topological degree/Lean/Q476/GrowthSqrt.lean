import Mathlib
import Q476.AlgoInterval

namespace Q476.Growth

open Q476.Algo Filter
open scoped Topology

/-- Natural floor sends negative rational endpoints to zero. -/
private theorem floor_sqrt_bounds (q : ℚ) :
    (Nat.sqrt ⌊q⌋₊ : ℝ) ≤ Real.sqrt (q : ℝ) ∧
      Real.sqrt (q : ℝ) ≤ (Nat.sqrt ⌊q⌋₊ : ℝ) + 1 := by
  constructor
  · by_cases hq : 0 ≤ q
    · apply Real.le_sqrt_of_sq_le
      have bound : (Nat.sqrt ⌊q⌋₊ : ℚ) ^ 2 ≤ q := by
        refine le_trans ?_ (Nat.floor_le hq)
        exact_mod_cast Nat.sqrt_le' ⌊q⌋₊
      exact_mod_cast bound
    · rw [Nat.floor_of_nonpos (le_of_not_ge hq), Nat.sqrt_zero, Nat.cast_zero]
      exact Real.sqrt_nonneg _
  · apply (Real.sqrt_le_left (by positivity)).mpr
    have bound : q ≤ ((Nat.sqrt ⌊q⌋₊ : ℚ) + 1) ^ 2 := by
      refine (Nat.lt_floor_add_one q).le.trans ?_
      exact_mod_cast Nat.succ_le_succ_sqrt' ⌊q⌋₊
    exact_mod_cast bound

/-- Round down to a multiple of 1/(n+1) using only integer and rational arithmetic. -/
def sqrtLower (q : ℚ) (n : ℕ) : ℚ :=
  (Nat.sqrt ⌊q * ((n : ℚ) + 1) ^ 2⌋₊ : ℚ) / ((n : ℚ) + 1)

theorem sqrtLower_bounds (q : ℚ) (n : ℕ) :
    (sqrtLower q n : ℝ) ≤ Real.sqrt (q : ℝ) ∧
      Real.sqrt (q : ℝ) ≤ (sqrtLower q n : ℝ) + 1 / ((n : ℝ) + 1) := by
  have pos : 0 < (n : ℝ) + 1 := by positivity
  have bound := floor_sqrt_bounds (q * ((n : ℚ) + 1) ^ 2)
  simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_add, Rat.cast_natCast, Rat.cast_one,
    Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq pos.le] at bound
  simp only [sqrtLower, Rat.cast_div, Rat.cast_natCast, Rat.cast_add, Rat.cast_one]
  rw [← add_div]
  exact ⟨(div_le_iff₀ pos).mpr bound.1, (le_div_iff₀ pos).mpr bound.2⟩

def sqrtInterval (a : RatInterval) : RatInterval :=
  ⟨fun n => sqrtLower (a.lower n) n,
   fun n => sqrtLower (a.upper n) n + 1 / ((n : ℚ) + 1)⟩

theorem sqrtInterval_encloses {a : RatInterval} {x : ℝ} (ha : a.Encloses x)
    (hx : 0 ≤ x) : (sqrtInterval a).Encloses (Real.sqrt x) := by
  have error : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have lower : Tendsto (fun n => (sqrtLower (a.lower n) n : ℝ)) atTop
      (𝓝 (Real.sqrt x)) := by
    have below := ha.lower_tendsto.sqrt.sub error
    rw [sub_zero] at below
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le below ha.lower_tendsto.sqrt ?_ ?_
    · exact fun n => sub_le_iff_le_add.mpr (sqrtLower_bounds (a.lower n) n).2
    · exact fun n => (sqrtLower_bounds (a.lower n) n).1
  apply RatInterval.Encloses.of_tendsto
  · intro n
    simp only [sqrtInterval, Rat.cast_add, Rat.cast_div, Rat.cast_natCast, Rat.cast_one]
    exact ⟨(sqrtLower_bounds (a.lower n) n).1.trans (Real.sqrt_le_sqrt (ha.bounds n).1),
      ((Real.sqrt_le_sqrt_iff (hx.trans (ha.bounds n).2)).mpr (ha.bounds n).2).trans
        (sqrtLower_bounds (a.upper n) n).2⟩
  · exact lower
  · have above := ha.upper_tendsto.sqrt.add error
    rw [add_zero] at above
    simp only [sqrtInterval, Rat.cast_add, Rat.cast_div, Rat.cast_natCast, Rat.cast_one]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ha.upper_tendsto.sqrt above ?_ ?_
    · exact fun n => (sqrtLower_bounds (a.upper n) n).2
    · exact fun n => add_le_add (sqrtLower_bounds (a.upper n) n).1 le_rfl

end Q476.Growth
