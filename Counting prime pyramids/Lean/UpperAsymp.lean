import Upper
namespace Guy
open Filter Real Asymptotics

lemma eventual_shift :
    ∀ᶠ n : ℕ in atTop, 1 + 4 * (Real.sqrt n + 1) ≤ 9 * ((n:ℝ) / log n ^ 3) := by
  have hl := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) (by norm_num : (0:ℝ) < 1/2)).eventuallyLE
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hl, eventually_gt_atTop (1:ℕ)] with n h hn
  have ht : 1 < (n:ℝ) := by exact_mod_cast hn
  have hp := Real.log_pos ht
  have hs : log (n:ℝ) ^ 3 ≤ Real.sqrt n := by
    rw [Real.sqrt_eq_rpow]
    simpa [Real.norm_eq_abs,abs_of_nonneg, hp.le,Real.rpow_nonneg (Nat.cast_nonneg n)] using h
  have hsq := Real.sq_sqrt (Nat.cast_nonneg n)
  have h1 : 1 ≤ Real.sqrt n := by nlinarith [Real.sqrt_nonneg (n:ℝ)]
  have h2 : Real.sqrt n ≤ (n:ℝ) / log n ^ 3 := by
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg (n:ℝ))]
  linarith

theorem upper_general (c : ℝ)
    (hd : (fun n : ℕ => D n - n / Real.log n * (1 + c/Real.log n)) =O[atTop]
      (fun n => (n:ℝ)/Real.log n^3)) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, Real.log (A n : ℝ) ≤
      n * (Real.log n - Real.log (Real.log n) - 1 + c/Real.log n) + C * ((n:ℝ)/Real.log n^2) := by
  obtain ⟨K,hK⟩ := hd.bound
  refine ⟨K+9, ?_⟩
  filter_upwards [hK,eventual_shift,eventually_gt_atTop (1:ℕ)] with n h s hn
  have ht : 1 < (n:ℝ) := by exact_mod_cast hn
  have hp := Real.log_pos ht
  have hn' : 0 < (n:ℝ) := by linarith
  have hD : 0 ≤ D n := by unfold D; positivity
  simp only [Real.norm_eq_abs, abs_of_pos (show 0 < (n:ℝ)/Real.log n^3 by positivity)] at h
  let x := D n + 1 + 4 * (Real.sqrt n + 1)
  have hx : 0 < x := by unfold x; positivity
  have hbound : x ≤ (n:ℝ)/log n * (1+c/log n+(K+9)/log n^2) := by
    rw [mul_add,show (n:ℝ)/log n * ((K+9)/log n^2) = (K+9)*((n:ℝ)/log n^3) by field_simp]
    unfold x
    linarith [le_trans (le_abs_self _) h]
  have hlog := Real.log_le_sub_one_of_pos (show 0 < x / ((n:ℝ)/log n) by positivity)
  rw [log_div hx.ne' (by positivity), log_div hn'.ne' hp.ne'] at hlog
  have hb : x / ((n:ℝ)/log n) ≤ 1+c/log n+(K+9)/log n^2 :=
    (div_le_iff₀ (by positivity)).2 (by rw [mul_comm]; exact hbound)
  apply le_trans (upper_shift n (by omega))
  rw [show (K+9)*((n:ℝ)/log n^2) = (n:ℝ)*((K+9)/log n^2) by ring, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ hn'.le
  change log x - 1 ≤ _
  linarith

theorem upper_asymp
    (hd : (fun n : ℕ => D n - n / Real.log n * (1 + (3/2 - 2*Real.log 2)/Real.log n)) =O[atTop]
       (fun n => (n:ℝ)/Real.log n^3)) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, Real.log (A n : ℝ) ≤
       n * (Real.log n - Real.log (Real.log n) - 1 + (3/2 - 2*Real.log 2)/Real.log n) +
       C * ((n:ℝ)/Real.log n^2) := upper_general _ hd
end Guy

