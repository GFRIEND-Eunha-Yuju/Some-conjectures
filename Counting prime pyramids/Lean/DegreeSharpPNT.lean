import Mathlib
import PrimeNumberTheoremAnd.MediumPNT
open Real Filter Asymptotics Chebyshev MeasureTheory
namespace Guy
set_option maxHeartbeats 800000

theorem theta_sharp :
    (theta - id) =O[atTop] (fun x : ℝ => x / log x ^ 2) := by
  have hs : sqrt =o[atTop] (fun x : ℝ => x / log x ^ 2) := by
    apply isLittleO_mul_iff_isLittleO_div _ |>.mp
    · conv => arg 2; ext; rw [mul_comm]
      apply isLittleO_mul_iff_isLittleO_div _ |>.mpr
      · simp_rw [div_sqrt, sqrt_eq_rpow, ← rpow_two]
        apply isLittleO_log_rpow_rpow_atTop _ (by simp)
      filter_upwards [eventually_gt_atTop 0] with x hx using sqrt_ne_zero'.mpr hx
    filter_upwards [eventually_gt_atTop 1] with x hx using pow_ne_zero _ (log_pos hx).ne'
  obtain ⟨c,hc,hm⟩ := MediumPNT
  have hp : (psi - id) =O[atTop] (fun x : ℝ => x / log x ^ 2) := by
    refine hm.trans (IsBigO.of_bound 1 ?_)
    have ht := (tendsto_rpow_atTop (show 0 < (1:ℝ)/10 by norm_num)).comp tendsto_log_atTop
    filter_upwards [eventually_gt_atTop 1, ht.eventually
      ((isLittleO_pow_exp_pos_mul_atTop 20 hc).bound (show 0 < (1:ℝ) by norm_num))] with x hx h
    have hl := log_pos hx
    have hx0 : 0 < x := by linarith
    simp only [Function.comp_apply, norm_of_nonneg (pow_nonneg (Real.rpow_nonneg hl.le _) _),
      norm_of_nonneg (Real.exp_pos _).le, one_mul] at h
    rw [← Real.rpow_mul_natCast hl.le, show (1:ℝ)/10 * ↑(20:ℕ) = 2 by norm_num, rpow_two] at h
    rw [norm_of_nonneg (by positivity), norm_of_nonneg (by positivity), one_mul,
      neg_mul, exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hx0.le (by positivity) h
  convert hp.sub (isBigO_psi_sub_theta_sqrt.trans hs.isBigO) using 1
  ext x
  simp only [Pi.sub_apply]
  ring

private noncomputable def W (k : ℕ) (x : ℝ) := x / log x ^ k
private noncomputable def V (k : ℕ) (x : ℝ) := (log x - k) / log x ^ (k+1)
private theorem WV {a x : ℝ} (ha : 2 ≤ a) (hx : a ≤ x) (k : ℕ) :
    IntervalIntegrable (V k) volume a x ∧
    (∫ t in a..x, V k t) = W k x - W k a := by
  have hlog : ∀ y ∈ Set.uIcc a x, 1 < y := by
    rw [Set.uIcc_of_le hx]
    exact fun y hy => lt_of_lt_of_le (by linarith) hy.1
  have hi : IntervalIntegrable (V k) volume a x := by
    apply ContinuousOn.intervalIntegrable
    intro y hy
    have he := hlog y hy
    have h0 : y ≠ 0 := by linarith
    have hl := log_pos he
    unfold V
    exact (((continuousAt_log h0).sub continuousAt_const).div
      ((continuousAt_log h0).pow (k+1)) (pow_ne_zero _ hl.ne')).continuousWithinAt
  refine ⟨hi, intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ hi⟩
  intro y hy
  have he := hlog y hy
  have h0 : y ≠ 0 := by linarith
  have hl := log_pos he
  unfold W V
  cases k with
  | zero => simpa [hl.ne'] using (hasDerivAt_id' y)
  | succ k =>
    convert (hasDerivAt_id' y).div ((hasDerivAt_log h0).pow (k+1)) (pow_ne_zero _ hl.ne') using 1
    push_cast
    simp only [Pi.pow_apply, pow_succ]
    field_simp


private noncomputable def J (x : ℝ) := theta x / (x * log x ^ 2)

private theorem Ji {a x : ℝ} (ha : 2 ≤ a) (hx : a ≤ x) :
    IntervalIntegrable J volume a x := by
  rw [intervalIntegrable_iff, Set.uIoc_of_le hx, ← integrableOn_Icc_iff_integrableOn_Ioc]
  exact (integrableOn_theta_div_id_mul_log_sq x).mono_set (Set.Icc_subset_Icc ha le_rfl)

private theorem J_error : (fun x => (∫ t in 2..x, J t) - W 2 x) =O[atTop] W 3 := by
  obtain ⟨C,hC,h⟩ := theta_sharp.exists_pos
  obtain ⟨a,ha⟩ := eventually_atTop.mp ((eventually_ge_atTop (2:ℝ)).and
    ((tendsto_log_atTop.eventually (eventually_ge_atTop (max C 6))).and h))
  have ha2 := (ha a le_rfl).1
  let B := |(∫ t in 2..a, J t) - W 2 a|
  have ht : ∀ᶠ x in atTop, B ≤ W 3 x := by
    have hh : (fun x : ℝ => log x ^ 3) =o[atTop] (fun x => x) := by
      simpa using isLittleO_log_rpow_rpow_atTop (3:ℝ) (by norm_num : (0:ℝ)<1)
    have hB : 0 < B+1 := by unfold B; positivity
    filter_upwards [eventually_gt_atTop 1,hh.bound (show 0 < 1/(B+1) by positivity)] with y hy hb
    have hl := log_pos hy
    have hy0 : 0 < y := by linarith
    rw [norm_of_nonneg (by positivity),norm_of_nonneg hy0.le, div_mul_eq_mul_div, one_mul] at hb
    apply le_trans (show B ≤ B+1 by linarith)
    exact (le_div_iff₀ (by positivity : 0 < log y ^ 3)).mpr (by nlinarith [(le_div_iff₀ hB).mp hb])
  refine IsBigO.of_bound 7 ?_
  filter_upwards [eventually_ge_atTop a,ht] with x hx hb
  obtain ⟨hi2,he2⟩ := WV ha2 hx 2
  obtain ⟨hi3,he3⟩ := WV ha2 hx 3
  have hm : |∫ t in a..x, J t - V 2 t| ≤ 6 * (W 3 x - W 3 a) := by
    rw [← he3, ← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.abs_integral_le_integral_abs hx).trans
      (intervalIntegral.integral_mono_on hx ((Ji ha2 hx).sub hi2).abs (hi3.const_mul _) ?_)
    intro t ht'
    obtain ⟨ht2,hl,hg⟩ := ha t ht'.1
    obtain ⟨hlC,hl6⟩ := max_le_iff.mp hl
    have ht0 : 0 < t := by linarith
    have hl0 : 0 < log t := by linarith
    simp only [Pi.sub_apply,id_eq,norm_eq_abs,abs_of_pos (show 0 < t / log t ^ 2 by positivity)] at hg
    have hg' : |theta t - t| ≤ t / log t := by
      refine hg.trans ?_
      field_simp
      exact hlC
    rw [abs_le] at hg'
    unfold J V
    norm_num
    rw [abs_le]
    constructor <;> field_simp <;> nlinarith [
      (le_div_iff₀ hl0).mp hg'.2, (div_le_iff₀ hl0).mp (show -t / log t ≤ theta t - t by rw [neg_div]; exact hg'.1)]
  rw [intervalIntegral.integral_sub (Ji ha2 hx) hi2, he2] at hm
  have ha0 : 0 ≤ W 3 a := by unfold W; have := log_pos (show 1 < a by linarith); positivity
  have hb' : |(∫ t in 2..a, J t) - W 2 a| ≤ W 3 x := hb
  rw [norm_eq_abs,norm_eq_abs,← intervalIntegral.integral_add_adjacent_intervals (Ji le_rfl ha2) (Ji ha2 hx)]
  exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp hm).1, (abs_le.mp hm).2,
    (abs_le.mp hb').1, (abs_le.mp hb').2,le_abs_self (W 3 x)])


theorem pi_sharp : (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - (x / Real.log x + x / Real.log x ^ 2)) =O[atTop] (fun x => x / Real.log x ^ 3) := by
  have h := theta_sharp.mul (isBigO_refl (fun x : ℝ => (log x)⁻¹) atTop)
  have h' : (fun x : ℝ => (theta x - x) / log x) =O[atTop] W 3 := by
    refine h.congr' (.of_forall fun x => (div_eq_mul_inv _ _).symm) (.of_forall fun x => ?_)
    unfold W
    dsimp only
    rw [← div_eq_mul_inv, div_div, ← pow_succ]
  refine (h'.add J_error).congr' ?_ (.of_forall fun _ => rfl)
  filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
  rw [primeCounting_eq_theta_div_log_add_integral hx]
  unfold J W
  ring
#print axioms pi_sharp
end Guy

