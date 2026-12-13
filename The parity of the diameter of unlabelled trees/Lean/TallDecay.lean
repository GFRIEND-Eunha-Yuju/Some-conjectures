import TallTail

open Filter Topology Real
namespace Walsh

private theorem tall_log (d : ℝ) (hd : 0 < d) :
    ∀ᶠ x : ℝ in atTop, 1 + 4 * Real.log x ≤
      (⌊x^(2/5:ℝ)⌋₊ : ℝ) * (d / (x^(3/4:ℝ))^(1/2:ℝ)) := by
  have hlo := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/40 by norm_num)).bound
    (show 0 < d / 16 by positivity)
  filter_upwards [hlo, eventually_ge_atTop 1,
    (tendsto_rpow_atTop (show (0:ℝ) < 2/5 by norm_num)).eventually (eventually_ge_atTop 2),
    (tendsto_rpow_atTop (show (0:ℝ) < 1/40 by norm_num)).eventually (eventually_ge_atTop (4/d))]
    with x hl hx h2 h4
  have xp : 0 < x := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx),
    abs_of_pos (by positivity : 0 < x^(1/40:ℝ))] at hl
  have h4' := (div_le_iff₀ hd).mp h4
  calc
    _ ≤ x^(1/40:ℝ) * d / 2 := by linarith
    _ = (x^(2/5:ℝ) / 2) * (d / (x^(3/4:ℝ))^(1/2:ℝ)) := by
      rw [← Real.rpow_mul xp.le, show (1/40:ℝ) = 2/5 - 3/4 * (1/2) by norm_num,
        Real.rpow_sub xp]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith [Nat.lt_floor_add_one (x^(2/5:ℝ))]

theorem tall_decay (r : ℕ → ℝ) (ρ : ℝ) (hr : ∀ k, 0 ≤ r k) (hp : 0 < ρ)
    (hs : HasSum (fun k => r k * ρ^k) 1)
    (hl : ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, c / (k : ℝ)^(3/2 : ℝ) ≤ r k * ρ^k) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m:ℝ) ≤ (n:ℝ)^(3/4:ℝ) → ∀ b : ℝ,
    (∀ z : ℝ, 0 < z → z < ρ →
      b*z^m ≤ (∑' k, r k * z^k)^⌊(n:ℝ)^(2/5:ℝ)⌋₊) → b*ρ^m ≤ 1 / (n:ℝ)^4 := by
  obtain ⟨d, hd, htail⟩ := tail_deficit r ρ hr hp hs hl
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hN.eventually (tall_log d hd),
    ((tendsto_rpow_atTop (show (0:ℝ) < 3/4 by norm_num)).comp hN).eventually htail,
    eventually_gt_atTop 0] with n hlog ht hn
  intro m hm b hb
  let x := (n:ℝ)^(3/4:ℝ)
  let H := ⌊(n:ℝ)^(2/5:ℝ)⌋₊
  have hx : 0 < x := by unfold x; positivity
  have hz : ρ * exp (-1/x) < ρ :=
    mul_lt_of_lt_one_right hp (Real.exp_lt_one_iff.mpr (by exact div_neg_of_neg_of_pos (by norm_num) hx))
  have h := hb _ (by positivity : 0 < ρ * exp (-1/x)) hz
  rw [mul_pow, ← Real.exp_nat_mul, ← mul_assoc] at h
  have hu : b*ρ^m * exp (m * (-1/x)) ≤ exp (H * (-(d / x^(1/2:ℝ)))) := by
    apply h.trans
    rw [Real.exp_nat_mul]
    refine pow_le_pow_left₀ (tsum_nonneg (fun k => mul_nonneg (hr k) (by positivity))) ?_ H
    exact ht.trans (by change 1 - d / x^(1/2:ℝ) ≤ _; linarith [Real.add_one_le_exp (-(d / x^(1/2:ℝ)))])
  apply le_of_mul_le_mul_right _ (exp_pos (m * (-1/x)))
  refine hu.trans ?_
  have hn' : 0 < (n:ℝ) := by positivity
  rw [one_div ((n : ℝ)^4), ← Real.exp_log hn', ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hm' : -1 ≤ (m:ℝ) * (-1 / x) := by rw [← mul_div_assoc, le_div_iff₀ hx]; change (m:ℝ) ≤ x at hm; linarith
  change 1 + 4 * Real.log (n:ℝ) ≤ (H:ℝ) * (d / x^(1/2:ℝ)) at hlog
  norm_num at hlog ⊢
  linarith

end Walsh
