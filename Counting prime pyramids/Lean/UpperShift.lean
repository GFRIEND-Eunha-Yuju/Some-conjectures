import Mathlib
namespace Guy
open Real

private theorem gain {x t : ℝ} (hx : 0 < x) (ht : 0 < t) (h : 4*(x+t) ≤ t^2) :
    (t+1)/(x+t) ≤ log (x+t) - log x := by
  let y := Real.sqrt (x/(x+t))
  have yp : 0 < y := by unfold y; positivity
  have yy : y^2 = x/(x+t) := Real.sq_sqrt (by positivity)
  have yo : y ≤ 1 := by
    have : y^2 ≤ 1 := yy.le.trans ((div_le_one (by positivity)).2 (by linarith))
    nlinarith
  have hy : t/(x+t) = 1-y^2 := by rw [yy]; field_simp; ring
  have hl := Real.log_le_sub_one_of_pos yp
  have he : log x - log (x+t) = 2 * log y := by
    rw [← log_div (by positivity) (by positivity), ← yy, log_pow]; norm_num
  have hf : 4 * (1/(x+t)) ≤ (t/(x+t))^2 := by field_simp; nlinarith
  rw [hy] at hf
  have hg : (1-y^2)^2 ≤ (2*(1-y))^2 := by
    apply pow_le_pow_left₀ <;> nlinarith
  rw [add_div, hy]
  nlinarith

theorem fac_shift {n d : ℕ} (hd : d ≤ n) (hp : 0 < d) :
    log (d.factorial : ℝ) / d ≤ log (d + 4 * (Real.sqrt n + 1)) - 1 := by
  let t := 4 * (Real.sqrt n + 1)
  have ht : 0 < t := by unfold t; positivity
  apply (div_le_iff₀ (by positivity : 0 < (d:ℝ))).2
  clear hp
  induction d with
  | zero => simp
  | succ d ih =>
    have hsum : ((d : ℝ) + 1) ≤ n := by exact_mod_cast hd
    have hh : 4 * ((d:ℝ)+1+t) ≤ t^2 := by
      unfold t
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg n), Real.sqrt_nonneg (n:ℝ)]
    have g := gain (x:=(d:ℝ)+1) (by positivity) ht hh
    have r := log_le_sub_one_of_pos (show 0 < ((d:ℝ)+t)/(d+1+t) by positivity)
    rw [log_div (by positivity) (by positivity)] at r
    have a : 1 - log ((d:ℝ)+1+t) + log ((d:ℝ)+1) ≤
        d * (log ((d:ℝ)+1+t) - log ((d:ℝ)+t)) := by
      have hh' : (t+1)/((d:ℝ)+1+t) + d * (1 - (d+t)/(d+1+t)) = 1 := by
        field_simp; ring
      nlinarith [mul_le_mul_of_nonneg_left r (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, log_mul (by positivity) (by positivity)]
    dsimp [t] at a
    nlinarith [ih (by omega)]
end Guy
