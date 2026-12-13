import Mathlib
import PrimeNumberTheoremAnd.MediumPNT
open Real Filter Asymptotics Chebyshev MeasureTheory
namespace Guy
set_option maxHeartbeats 800000

theorem theta_sharper :
    (theta - id) =O[atTop] (fun x : ℝ => x / log x ^ 8) := by
  have hs : sqrt =o[atTop] (fun x : ℝ => x / log x ^ 8) := by
    apply isLittleO_mul_iff_isLittleO_div _ |>.mp
    · conv => arg 2; ext; rw [mul_comm]
      apply isLittleO_mul_iff_isLittleO_div _ |>.mpr
      · simp_rw [div_sqrt, sqrt_eq_rpow, ← Real.rpow_natCast]
        apply isLittleO_log_rpow_rpow_atTop _ (by simp)
      filter_upwards [eventually_gt_atTop 0] with x hx using sqrt_ne_zero'.mpr hx
    filter_upwards [eventually_gt_atTop 1] with x hx using pow_ne_zero _ (log_pos hx).ne'
  obtain ⟨c,hc,hm⟩ := MediumPNT
  have hp : (psi - id) =O[atTop] (fun x : ℝ => x / log x ^ 8) := by
    refine hm.trans (IsBigO.of_bound 1 ?_)
    have ht := (tendsto_rpow_atTop (show 0 < (1:ℝ)/10 by norm_num)).comp tendsto_log_atTop
    filter_upwards [eventually_gt_atTop 1, ht.eventually
      ((isLittleO_pow_exp_pos_mul_atTop 80 hc).bound (show 0 < (1:ℝ) by norm_num))] with x hx h
    have hl := log_pos hx
    have hx0 : 0 < x := by linarith
    simp only [Function.comp_apply, norm_of_nonneg (pow_nonneg (Real.rpow_nonneg hl.le _) _),
      norm_of_nonneg (Real.exp_pos _).le, one_mul] at h
    rw [← Real.rpow_mul_natCast hl.le, show (1:ℝ)/10 * ↑(80:ℕ) = 8 by norm_num, show (8:ℝ) = ↑(8:ℕ) by norm_num, rpow_natCast] at h
    rw [norm_of_nonneg (by positivity), norm_of_nonneg (by positivity), one_mul,
      neg_mul, exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hx0.le (by positivity) h
  convert hp.sub (isBigO_psi_sub_theta_sqrt.trans hs.isBigO) using 1
  ext x
  simp only [Pi.sub_apply]
  ring



private theorem uniform_error : ∀ᶠ n : ℕ in atTop, ∀ v : ℕ, (v:ℝ) ≤ 5*n →
    |theta v - v| ≤ n / (8 * log n ^ 4) := by
  obtain ⟨C,hC,hm⟩ := theta_sharper.exists_pos
  have hsm : (fun x : ℝ => log x ^ 4) =o[atTop] sqrt := by
    change (fun x : ℝ => log x ^ 4) =o[atTop] (fun x => sqrt x)
    simpa [Real.sqrt_eq_rpow] using isLittleO_log_rpow_rpow_atTop (↑(4:ℕ)) (by norm_num : (0:ℝ)<1/2)
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hl := tendsto_log_atTop.comp hn
  have hs := tendsto_sqrt_atTop.comp hn
  obtain ⟨A,hA⟩ := eventually_atTop.mp hm
  filter_upwards [hl.eventually (eventually_ge_atTop 1),
    ((tendsto_pow_atTop (show 4 ≠ 0 by decide)).comp hl).eventually (eventually_ge_atTop (10240*C)),
    hn.eventually (hsm.bound (show (0:ℝ)<1/32 by norm_num)), hs.eventually (eventually_ge_atTop A),
    eventually_ge_atTop 2] with n h1 h2 h3 h4 h5
  intro v hv
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  change 1 ≤ log n at h1
  change 10240*C ≤ log n ^ 4 at h2
  change A ≤ sqrt n at h4
  have hlog : 0 < log n := by linarith
  by_cases h : (v:ℝ) < sqrt n
  · have ht := theta_le_log4_mul_x (show (0:ℝ) ≤ v by positivity)
    have hl4 : log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)]
    have hu : |theta v - v| ≤ 4 * sqrt n := by
      rw [abs_le]
      constructor <;> nlinarith [theta_nonneg v, Nat.cast_nonneg (α:=ℝ) v]
    simp only [Real.norm_of_nonneg (pow_nonneg hlog.le 4), Real.norm_of_nonneg (sqrt_nonneg _)] at h3
    apply hu.trans
    apply (le_div_iff₀ (by positivity : 0 < 8 * log n ^ 4)).mpr
    nlinarith [Real.sq_sqrt hn0.le, mul_le_mul_of_nonneg_left h3 (sqrt_nonneg (n:ℝ))]
  · have hv' := le_of_not_gt h
    have hv0 := (sqrt_pos.mpr hn0).trans_le hv'
    have hvlog := log_le_log (sqrt_pos.mpr hn0) hv'
    rw [log_sqrt hn0.le] at hvlog
    have hve := hA (v:ℝ) (h4.trans hv')
    simp only [Pi.sub_apply,id_eq,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ (v:ℝ) / log v ^ 8 by positivity)] at hve
    refine hve.trans ?_
    rw [← mul_div_assoc]
    have hp : 0 < log v := by linarith
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hw := pow_le_pow_left₀ (by positivity : 0 ≤ log n / 2) hvlog 8
    calc
      _ ≤ C * (5 * n) * (8 * log n ^ 4) := by gcongr
      _ ≤ (n:ℝ) * (log n / 2)^8 := by
        nlinarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ (n:ℝ) * log n ^ 4 by positivity)]
      _ ≤ _ := by gcongr

theorem prime_interval : ∀ᶠ n : ℕ in atTop, ∀ v h : ℕ, v ≤ 2*n+1 → h ≤ n →
    (n:ℝ)/(2 * Real.log n ^ 4) ≤ h →
    (h:ℝ)/Real.log n ≤ ((Nat.primeCounting (v + 2*h) - Nat.primeCounting v : ℕ) : ℝ) := by
  filter_upwards [uniform_error, eventually_ge_atTop 2,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop (2 * log 5))] with n hu hn hl
  intro v h hv hh hb
  have hn1 : 1 < (n:ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hn0 : 0 < (n:ℝ) := by linarith
  have hp := log_pos hn1
  have hv' : ((v+2*h:ℕ):ℝ) ≤ 5*n := by exact_mod_cast (by omega : v+2*h ≤ 5*n)
  have h1 := (abs_le.mp (hu (v+2*h) hv')).1
  have h2 := (abs_le.mp (hu v (by exact_mod_cast (by omega : v ≤ 5*n)))).2
  have h3 : (n:ℝ)/(8 * log n ^ 4) ≤ h/4 := by
    convert div_le_div_of_nonneg_right hb (by norm_num : (0:ℝ)≤4) using 1
    ring
  push_cast at h1
  have hd : (3/2:ℝ)*h ≤ theta (v+2*(h:ℝ)) - theta v := by linarith
  have hsub := Nat.primesLE_mono (show v ≤ v+2*h by omega)
  have he := Finset.sum_sdiff (f := fun p : ℕ => log p) hsub
  rw [← theta_eq_sum_primesLE_log,← theta_eq_sum_primesLE_log] at he
  push_cast at he
  have hsum : ∑ p ∈ (v+2*h).primesLE \ v.primesLE, log p ≤
      ∑ _p ∈ (v+2*h).primesLE \ v.primesLE, (3/2:ℝ)*log n := by
    apply Finset.sum_le_sum
    intro p hmem
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hmem).1
    have hp0 : (0:ℝ) < p := by exact_mod_cast hprime.pos
    have hpp : (p:ℝ) ≤ 5*n := (Nat.cast_le.mpr hle).trans hv'
    have hlog := log_le_log hp0 hpp
    rw [log_mul (by norm_num) hn0.ne'] at hlog
    change 2 * log 5 ≤ log n at hl
    linarith
  rw [Finset.sum_const,Finset.card_sdiff_of_subset hsub,Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting,nsmul_eq_mul] at hsum
  apply (div_le_iff₀ hp).mpr
  linarith

#print axioms prime_interval
end Guy

