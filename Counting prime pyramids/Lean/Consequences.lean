import Mathlib

open Real Filter Asymptotics Topology

namespace PrimeRows

def Expansion (A : ℕ → ℕ) : Prop :=
  (fun n : ℕ => log (A n) - (n : ℝ) * (log n - log (log n) - 1 +
     (3/2 - 2 * log 2) / log n)) =O[atTop] (fun n : ℕ => (n : ℝ) / log n ^ 2)

variable {A : ℕ → ℕ}

private theorem large_log : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem Expansion.center (h : Expansion A) :
    Tendsto (fun n : ℕ => log (A n) / n - (log n - log (log n) - 1)) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := h.bound
  have ha : Tendsto (fun n : ℕ => C / log n ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp large_log)
  have hb : Tendsto (fun n : ℕ => (3/2 - 2 * log 2) / log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop large_log
  have herr : Tendsto (fun n : ℕ => log (A n) / n - (log n - log (log n) - 1 +
      (3/2 - 2 * log 2) / log n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ ha
    filter_upwards [hC, eventually_gt_atTop 0] with n hn hp
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hp
    rw [div_sub' hn'.ne', norm_div, Real.norm_of_nonneg hn'.le,
        div_le_iff₀ hn']
    rw [Real.norm_of_nonneg (show 0 ≤ (n : ℝ) / log n ^ 2 by positivity)] at hn
    exact hn.trans_eq (by ring)
  simpa only [sub_add_eq_sub_sub, sub_add_cancel, zero_add] using herr.add hb

theorem Expansion.root (h : Expansion A) (hp : ∀ᶠ n in atTop, 0 < A n) :
    (fun n : ℕ => (A n : ℝ) ^ (1 / (n : ℝ))) ~[atTop]
      (fun n => (n : ℝ) / (exp 1 * log n)) := by
  have hn : ∀ᶠ n : ℕ in atTop, 1 < (n : ℝ) := tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop 1)
  apply (isEquivalent_iff_tendsto_one _).2
  · have he := h.center.rexp
    rw [exp_zero] at he
    refine he.congr' ?_
    filter_upwards [hp, hn] with n hp' hn'
    have hl := log_pos hn'
    have ha : 0 < (A n : ℝ) := by exact_mod_cast hp'
    dsimp
    rw [exp_sub, exp_sub, exp_sub, exp_log (by linarith : 0 < (n : ℝ)), exp_log hl,
      Real.rpow_def_of_pos ha, ← div_div]
    simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  · filter_upwards [hn] with n hn'
    have hl := log_pos hn'
    have : 0 < (n : ℝ) := by linarith
    positivity

private theorem fact :
    Tendsto (fun n : ℕ => log n.factorial / (n * log n)) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => 1 - 1 / log n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop large_log)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have h1 : 1 < (n : ℝ) := by exact_mod_cast hn
    have h2 : 0 < (n : ℝ) := by linarith
    have hl := log_pos h1
    have hf : 0 < (n.factorial : ℝ) := by positivity
    have hh := Real.log_le_log (by positivity) (Real.pow_div_factorial_le_exp (n : ℝ) h2.le n)
    rw [log_div (by positivity) hf.ne', log_pow, log_exp] at hh
    rw [le_div_iff₀ (by positivity)]
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have h1 : 1 < (n : ℝ) := by exact_mod_cast hn
    have h2 : 0 < (n : ℝ) := by linarith
    have hl := log_pos h1
    rw [div_le_iff₀ (by positivity), one_mul, ← log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow n)

theorem Expansion.factorial (h : Expansion A) :
    Tendsto (fun n : ℕ => log (A n) / log n.factorial) atTop (𝓝 1) := by
  have hlog : Tendsto (fun n : ℕ => log (log n) / log n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp large_log
  have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hlog).sub
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop large_log)
  have h2 := (h1.add (h.center.div_atTop large_log)).div fact one_ne_zero
  simp only [sub_zero, add_zero, div_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hp : 1 < (n : ℝ) := by exact_mod_cast hn
  have hl := log_pos hp
  have h0 : 0 < (n : ℝ) := by linarith
  dsimp
  rw [div_div_eq_mul_div]
  congr 1
  field_simp
  ring

theorem Expansion.superexp (h : Expansion A) (hp : ∀ᶠ n in atTop, 0 < A n) :
    Tendsto (fun n : ℕ => (A n : ℝ) ^ (1 / (n : ℝ))) atTop atTop := by
  apply (h.root hp).symm.tendsto_atTop
  have ht : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  suffices hsmall : Tendsto (fun n : ℕ => exp 1 * (log n / n)) atTop (𝓝[>] 0) by
    simpa [Function.comp_def, ← mul_div_assoc] using tendsto_inv_nhdsGT_zero.comp hsmall
  exact tendsto_inf.2 ⟨
    (by simpa using ht.const_mul (exp 1)), tendsto_principal.2 (by
      filter_upwards [eventually_gt_atTop 1] with n hn
      have h1 : 1 < (n : ℝ) := by exact_mod_cast hn
      have hl := log_pos h1
      have h0 : 0 < (n : ℝ) := by linarith
      rw [Set.mem_Ioi]
      positivity)⟩

end PrimeRows

#print axioms PrimeRows.Expansion.factorial
#print axioms PrimeRows.Expansion.root
#print axioms PrimeRows.Expansion.superexp
