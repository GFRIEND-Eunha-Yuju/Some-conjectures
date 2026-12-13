import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

open Filter Topology

namespace Walsh.Otter

/-- The common leading constant for the two Cayley coefficients in the
critical normalisation follows directly from Stirling's formula. -/
theorem stirling_limits :
    ∃ A : ℝ, 0 < A ∧
      Tendsto (fun k : ℕ =>
        (if k = 0 then (0 : ℝ) else (k : ℝ) ^ (k-1) * Real.exp (-(k : ℝ)) / k.factorial) *
          (k : ℝ) ^ (3/2 : ℝ)) atTop (𝓝 A) ∧
      Tendsto (fun k : ℕ =>
        ((if k = 0 then (0 : ℝ) else (k : ℝ) ^ (k-1) * Real.exp (-(k : ℝ)) / k.factorial) / k) *
          (k : ℝ) ^ (5/2 : ℝ)) atTop (𝓝 A) := by
  obtain ⟨a, ha, ht⟩ := Stirling.stirlingSeq_has_pos_limit_a
  have h : Tendsto (fun k : ℕ =>
      (if k = 0 then (0 : ℝ) else (k : ℝ) ^ (k-1) * Real.exp (-(k : ℝ)) / k.factorial) *
        (k : ℝ) ^ (3/2 : ℝ)) atTop (𝓝 (1 / (Real.sqrt 2 * a))) := by
    refine (tendsto_const_nhds.div (ht.const_mul (Real.sqrt 2)) (by positivity)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
    have he : Real.exp (k : ℝ) = Real.exp 1 ^ k := by
      simp
    have hp : (k : ℝ) ^ k = (k : ℝ) ^ (k - 1) * k := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    change 1 / (Real.sqrt 2 * Stirling.stirlingSeq k) = _
    simp only [Stirling.stirlingSeq, ite_eq_right hk.ne', Real.exp_neg, he, div_pow, hp,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hk', Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    field_simp
  refine ⟨1 / (Real.sqrt 2 * a), by positivity, h, h.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  rw [show (5/2 : ℝ) = 1 + 3/2 by norm_num, Real.rpow_add hk', Real.rpow_one]
  field_simp

end Walsh.Otter
