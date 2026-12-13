import UpperBulkUniform
import UpperBulkSum
import UpperAsymp
import DegreeFinal

open Filter Real Asymptotics
namespace Q404

theorem avg_expansion :
    (fun n : ℕ => avg n - n / Real.log n * (1 + (3/2 - 2*Real.log 2)/Real.log n)) =O[atTop]
       (fun n => (n:ℝ)/Real.log n^3) := by
  obtain ⟨K,hK⟩ := Guy.D_sharp.bound
  refine IsBigO.of_bound (40 + K) ?_
  filter_upwards [hK,bulk_pos,reserve_size,log_large 1] with n hh hn hs hl
  have hp : 0 < log n := by linarith
  have h4 : (n:ℝ)/log n^4 ≤ n/log n^3 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hl (by norm_num))
  simp only [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ (n:ℝ)/Real.log n^3 by positivity)] at hh ⊢
  apply le_trans (abs_sub_le _ (Guy.D n) _)
  linarith [avg_diff n hn]
end Q404

theorem Guy.upper_sharp :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, Real.log (Guy.A n : ℝ) ≤
       n * (Real.log n - Real.log (Real.log n) - 1 + (3/2 - 2*Real.log 2)/Real.log n) +
       C * ((n:ℝ)/Real.log n^2) := Guy.upper_asymp Guy.D_sharp

#print axioms Q404.avg_expansion
#print axioms Q404.avg_uniform
#print axioms Guy.upper_sharp
