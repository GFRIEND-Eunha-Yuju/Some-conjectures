import Degree
open Filter Asymptotics Finset
namespace Guy

theorem sqlog_bound (x n : ℝ) (hx : 0 < x) (hn : 0 < n) (hxn : x ≤ 2*n) :
    x * (Real.log n - Real.log x)^2 ≤ 4*n := by
  by_cases h : x ≤ n
  · have hnon := Real.log_le_log hx h
    have hsq := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (div_pos hn hx))
    rw [Real.log_sqrt (div_nonneg hn.le hx.le), Real.log_div hn.ne' hx.ne'] at hsq
    have hu := pow_le_pow_left₀ (by linarith : 0 ≤ Real.log n - Real.log x)
      (by linarith : Real.log n - Real.log x ≤ 2 * Real.sqrt (n/x)) 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hu
    calc
      _ ≤ x * (2^2 * (n/x)) := mul_le_mul_of_nonneg_left hu hx.le
      _ = _ := by field_simp; ring
  · have hu := Real.log_le_sub_one_of_pos (div_pos hx hn)
    rw [Real.log_div hx.ne' hn.ne'] at hu
    have hd := Real.log_le_log hn (le_of_not_ge h)
    have h1 : Real.log x - Real.log n ≤ 1 := by linarith [(div_le_iff₀ hn).2 hxn]
    have hm : (Real.log n - Real.log x)^2 ≤ 1 := by nlinarith
    nlinarith

set_option maxHeartbeats 800000 in
theorem pi_sharp_large (x n P C : ℝ) (hx : 0 < x) (hn : 0 < n) (hxn : x ≤ 2*n)
    (hc : 0 ≤ C) (hl : 1 ≤ Real.log n) (hk : 1 ≤ Real.log x) (hkn : Real.log n ≤ 2*Real.log x)
    (h : |P - (x/Real.log x + x/Real.log x^2)| ≤ C * (x/Real.log x^3)) :
    |P * Real.log n^3 - (x*Real.log n^2 + x*Real.log n*(1 + Real.log n - Real.log x))| ≤
        (16*C+40)*n := by
  let K := Real.log x
  let L := Real.log n
  let d := L-K
  have hK : 0 < K := by unfold K; linarith
  have hL : 0 < L := by unfold L; linarith
  have hrat : L/K ≤ 2 := (div_le_iff₀ hK).mpr hkn
  have hh := sqlog_bound x n hx hn hxn
  change x * d^2 ≤ 4*n at hh
  have hab : x*|d| ≤ 3*n := by
    have ht : 2*|d| ≤ 1+d^2 := by nlinarith [sq_nonneg (|d|-1),sq_abs d]
    nlinarith [mul_le_mul_of_nonneg_left ht hx.le]
  have ha : |(P-(x/K+x/K^2))*L^3| ≤ 16*C*n := by
    rw [abs_mul, abs_of_pos (pow_pos hL 3)]
    calc
      _ ≤ C*(x/K^3)*L^3 := mul_le_mul_of_nonneg_right h (by positivity)
      _ = C*x*(L/K)^3 := by ring
      _ ≤ C*(2*n)*2^3 := by gcongr
      _ = _ := by ring
  have hb : |x*d^2*(L/K)| ≤ 8*n := by
    rw [abs_of_nonneg (by positivity : 0 ≤ x*d^2*(L/K))]
    calc
      _ ≤ 4*n*2 := by gcongr
      _ = _ := by ring
  have hd : |x*d*(L/K)*(L/K+1)| ≤ 18*n := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hx, abs_of_pos (div_pos hL hK),
      abs_of_pos (by positivity : 0 < L/K+1)]
    calc
      _ ≤ 3*n*2*(2+1) := by gcongr
      _ = _ := by ring
  change |P*L^3-(x*L^2+x*L*(1+L-K))| ≤ _
  rw [show P*L^3-(x*L^2+x*L*(1+L-K)) =
    (P-(x/K+x/K^2))*L^3 + x*d^2*(L/K) + x*d*(L/K)*(L/K+1) by unfold d; field_simp; ring]
  rw [abs_le] at ha hb hd ⊢
  constructor <;> linarith


theorem pi_sharp_small (k : ℕ) (n : ℝ) (hk : 1 ≤ (k:ℝ)) (hkn : (k:ℝ) ≤ Real.sqrt n)
    (hn : 0 < n) (hl : 1 ≤ Real.log n) (hs : Real.log n^3 ≤ Real.sqrt n) :
    |(Nat.primeCounting k:ℝ)*Real.log n^3 -
      (k*Real.log n^2 + k*Real.log n*(1 + Real.log n - Real.log k))| ≤ 5*n := by
  have hkl := Real.log_nonneg hk
  have hln : 0 < Real.log n := by linarith
  have hm := Real.log_le_log (by linarith : 0 < (k:ℝ)) hkn
  rw [Real.log_sqrt hn.le] at hm
  have hp : (Nat.primeCounting k:ℝ) ≤ 2*k := by
    have hb : Nat.primeCounting k ≤ k+1 := Nat.count_le _
    have : (Nat.primeCounting k:ℝ) ≤ k+1 := by exact_mod_cast hb
    linarith
  have hprod : (k:ℝ)*Real.log n^3 ≤ n := calc
    _ ≤ Real.sqrt n * Real.sqrt n := by gcongr
    _ = n := Real.mul_self_sqrt hn.le
  have hb : (k:ℝ) * Real.log n^2 ≤ n :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide : 2 ≤ 3)) (by positivity)) hprod
  have hc : (k:ℝ)*Real.log n*(1+Real.log n-Real.log k) ≤ 2*n := by
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1+Real.log n-Real.log k ≤ 2*Real.log n)
      (by positivity : 0 ≤ (k:ℝ)*Real.log n)]
  have hd := mul_le_mul_of_nonneg_right hp (pow_pos hln 3).le
  apply abs_le.mpr
  constructor
  · linarith [show 0 ≤ (Nat.primeCounting k:ℝ)*Real.log n^3 by positivity]
  · have ht : 0 ≤ 1 + Real.log n - Real.log k := by linarith
    linarith [show 0 ≤ (k:ℝ)*Real.log n*(1+Real.log n-Real.log k) by positivity,
      show 0 ≤ (k:ℝ)*Real.log n^2 by positivity]

def SharpPNT : Prop :=
  (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - (x / Real.log x + x / Real.log x ^ 2)) =O[atTop]
    (fun x => x / Real.log x ^ 3)

theorem pi_uniform_sharp (hp : SharpPNT) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 0 < k → k ≤ 2*n →
      |(Nat.primeCounting k:ℝ)*Real.log n^3 -
        (k*Real.log n^2 + k*Real.log n*(1 + Real.log n - Real.log k))| ≤ C*n := by
  obtain ⟨C,hC,h⟩ := hp.exists_pos
  refine ⟨16*C+40, by positivity, ?_⟩
  obtain ⟨K,hK⟩ := eventually_atTop.mp (h.bound.and (Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)))
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hs := (isLittleO_log_rpow_rpow_atTop (3:ℝ) (by norm_num : (0:ℝ)<1/2)).bound (show (0:ℝ)<1 by norm_num)
  filter_upwards [ht.eventually hs, ht.eventually (Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)),
      ht.eventually (Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop K)), ht.eventually (eventually_gt_atTop 0)]
      with n h1 h2 h3 h4
  intro k hk hk2
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  by_cases hm : (k:ℝ) ≤ Real.sqrt n
  · have hs' : Real.log n^3 ≤ Real.sqrt n := by
      rw [Real.sqrt_eq_rpow]
      norm_num [Real.rpow_natCast_mul, Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg
        (show (0:ℝ) ≤ (n:ℝ)^(1/2:ℝ) by positivity)] at h1
      exact (le_abs_self _).trans (by rw [abs_pow]; exact h1)
    exact (pi_sharp_small k n hk' hm h4 h2 hs').trans (by gcongr; linarith)
  · have hm' := lt_of_not_ge hm
    have hlog := Real.log_le_log (Real.sqrt_pos.mpr h4) hm'.le
    rw [Real.log_sqrt h4.le] at hlog
    obtain ⟨ha,hb⟩ := hK k (le_trans h3 hm'.le)
    apply pi_sharp_large _ _ _ _ (by positivity) h4 (by exact_mod_cast hk2) hC.le h2 hb (by linarith)
    have hkpos : 0 < Real.log k := lt_of_lt_of_le zero_lt_one hb
    simpa only [Real.norm_eq_abs, abs_of_pos (show 0 < (k:ℝ)/Real.log k^3 by positivity),
      Nat.floor_natCast] using ha
end Guy

