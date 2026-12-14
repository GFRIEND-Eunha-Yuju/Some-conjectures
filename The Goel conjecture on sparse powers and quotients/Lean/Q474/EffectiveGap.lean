import Q474.Joint
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int

open OAI.NumberTheory.Transcendence.Arith
namespace Q474
variable {K : Type*} [Field K] [NumberField K]

theorem time_height (m : ℕ) (hm : 0 < m) : height (m : K) = Real.log m := by
  have h := height_intCast K (m : ℤ)
  have h' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  simpa [Int.norm_natCast, max_eq_right h'] using h

theorem support_gap {ι : Type*} [Finite ι] (x : ι → K)
    (i j : ι) (hj : x j ≠ 0) (u : K) (m a b : ℕ) (hm : 0 < m)
    (he : x i / x j = ((m : K) ^ a / (m : K) ^ b) * u ^ m)
    (loss cost slope logCoeff fixedCost scale : ℝ)
    (B C : ℕ) (hcut : cutoff B C < m)
    (hscale : 0 < scale) (hslope : 1 ≤ scale * (height u - 2 * slope))
    (hb : scale * ((a : ℝ) + b + 2 * logCoeff) ≤ B)
    (hc : scale * (2 * (fixedCost + cost)) ≤ C)
    (hupper : loss ≤ slope * m + logCoeff * Real.log m + fixedCost) :
    2 * (loss + cost) < absoluteHeight x := by
  have h := mixed_ratio_bound x i j hj u (m : K) (by exact_mod_cast hm.ne') m a b he
  rw [time_height m hm, projectiveHeight_eq (Set.finite_range x)] at h
  apply Counting.gap_after_cutoff B C m hcut (height u) ((a : ℝ) + b)
    cost slope logCoeff fixedCost scale _ loss hscale hslope hb hc _ hupper
  rw [mul_comm (height u)]
  exact h

theorem slope_scale_exists (u : K) (hu : Function.Injective (fun n : ℕ => u ^ n)) :
    ∃ N : ℕ, 0 < N ∧ 4 ≤ (N : ℝ) * height u := by
  have hp := positive_slope u hu
  obtain ⟨n,hn⟩ := exists_nat_gt (4 / height u)
  have hpos : (0 : ℝ) < n := lt_trans (by positivity) hn
  exact ⟨n, by exact_mod_cast hpos, ((div_lt_iff₀ hp).mp hn).le⟩

end Q474
