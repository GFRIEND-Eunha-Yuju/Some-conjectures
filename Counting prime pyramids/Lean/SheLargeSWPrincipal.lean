import Mathlib
import PrimeNumberTheoremAnd.MediumPNT
import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Imprimitive.ChebyshevCorrection

namespace Q404
open Filter Real Asymptotics Chebyshev BombieriVinogradov.SiegelWalfisz
set_option maxHeartbeats 1200000

private theorem psi_log (k : ℕ) :
    (psi - id) =O[atTop] (fun x : ℝ => x / log x ^ k) := by
  obtain ⟨c,hc,hm⟩ := MediumPNT
  refine hm.trans (IsBigO.of_bound 1 ?_)
  have ht := (tendsto_rpow_atTop (show 0 < (1:ℝ)/10 by norm_num)).comp tendsto_log_atTop
  filter_upwards [eventually_gt_atTop 1, ht.eventually
    ((isLittleO_pow_exp_pos_mul_atTop (10*k) hc).bound (show 0 < (1:ℝ) by norm_num))] with x hx h
  have hl := log_pos hx
  have hx0 : 0 < x := by linarith
  simp only [Function.comp_apply, norm_of_nonneg (pow_nonneg (Real.rpow_nonneg hl.le _) _),
    norm_of_nonneg (Real.exp_pos _).le, one_mul] at h
  rw [← Real.rpow_mul_natCast hl.le, show (1:ℝ)/10 * ↑(10*k:ℕ) = (k : ℝ) by push_cast; ring,
    Real.rpow_natCast] at h
  rw [norm_of_nonneg (by positivity), norm_of_nonneg (by positivity), one_mul,
    neg_mul, exp_neg, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left hx0.le (by positivity) h

private theorem small_log (k : ℕ) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ y : ℝ in atTop, c * log y ^ k ≤ sqrt y := by
  have h : (fun y : ℝ => log y ^ k) =o[atTop] sqrt := by
    change (fun y : ℝ => log y ^ k) =o[atTop] (fun y : ℝ => sqrt y)
    simp_rw [sqrt_eq_rpow, ← Real.rpow_natCast]
    exact isLittleO_log_rpow_rpow_atTop _ (by norm_num)
  filter_upwards [h.bound (inv_pos.mpr hc), eventually_gt_atTop 1] with y he hy
  have hl := log_pos hy
  simp only [norm_of_nonneg (pow_nonneg hl.le _), norm_of_nonneg (sqrt_nonneg _)] at he
  exact (le_inv_mul_iff₀ hc).mp he

theorem prefix_psi (k : ℕ) :
    ∀ᶠ y : ℝ in atTop, ∀ x : ℝ, 0 ≤ x → x ≤ y → |psi x - x| ≤ y / log y ^ k / 2 := by
  obtain ⟨C,hC,h⟩ := (psi_log (k+1)).exists_pos
  obtain ⟨b, hb⟩ := eventually_atTop.1 h.bound
  have h4 : 0 < log 4 := log_pos (by norm_num)
  filter_upwards [eventually_gt_atTop 1, small_log k (2 * (log 4 + 5)) (by positivity),
    tendsto_log_atTop.eventually (eventually_ge_atTop ((2:ℝ)^(k+2)*C)),
    tendsto_sqrt_atTop.eventually (eventually_ge_atTop b)] with y hy hsmall hlarge hu
  have hl := log_pos hy
  have hy' : 0 < y := by linarith
  intro x hx hxy
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), le_div_iff₀ (by positivity)]
  rcases le_total x (sqrt y) with hx'|hx'
  · have hpx : |psi x - x| ≤ (log 4 + 5) * sqrt y := by
      have hpx' := psi_le_const_mul_self hx
      have hpos := psi_nonneg x
      have hm := mul_le_mul_of_nonneg_left hx' (by positivity : 0 ≤ log 4 + 5)
      apply abs_le.mpr; constructor <;> linarith
    calc
      _ ≤ ((log 4 + 5) * sqrt y) * 2 * log y ^ k := by gcongr
      _ = sqrt y * (2 * (log 4 + 5) * log y ^ k) := by ring
      _ ≤ sqrt y * sqrt y := by gcongr
      _ = y := Real.mul_self_sqrt hy'.le
  have hlx : log y / 2 ≤ log x := by
    rw [← log_sqrt hy'.le]
    exact log_le_log (by positivity) hx'
  have hlxp : 0 < log x := by linarith
  have he := hb x (hu.trans hx')
  change ‖psi x - x‖ ≤ C * ‖x / log x ^ (k+1)‖ at he
  rw [Real.norm_eq_abs, norm_of_nonneg (by positivity)] at he
  have hpow := pow_le_pow_left₀ hl.le (show log y ≤ 2 * log x by linarith) k
  calc
    _ ≤ C * (x / log x ^ (k+1)) * 2 * (2 * log x) ^ k := by gcongr
    _ = x * (2^(k+2)*C / (2 * log x)) := by rw [mul_pow]; field_simp; ring
    _ ≤ x * 1 := by
      apply mul_le_mul_of_nonneg_left _ hx
      rw [div_le_one (by positivity)]
      linarith
    _ ≤ y := by simpa using hxy
end Q404

namespace Q404
open Filter Real Asymptotics Chebyshev BombieriVinogradov.SiegelWalfisz
set_option maxHeartbeats 1600000

private theorem correction {q x : ℕ} [NeZero q] (hx : 0 < x) :
    ‖characterChebyshevSum x (1 : DirichletCharacter ℂ q) - (psi x : ℂ)‖ ≤
        log q * log x / log 2 := by
  have h := norm_characterChebyshevSum_sub_primitive_le (NeZero.ne q)
    (1 : DirichletCharacter ℂ q) hx
  have eq : characterChebyshevSum x (1 : DirichletCharacter ℂ q).primitiveCharacter =
      (psi x : ℂ) := by
    have hLevel : (1 : DirichletCharacter ℂ q).conductor = 1 :=
      @DirichletCharacter.conductor_one ℂ inferInstance q inferInstance
    rw [@DirichletCharacter.primitiveCharacter_one ℂ inferInstance q inferInstance,
      hLevel, Chebyshev.psi, Nat.floor_natCast]
    have hOne (n : ℕ) : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
      rw [show (n : ZMod 1) = 1 from Subsingleton.elim _ _]
      exact map_one _
    simp only [characterChebyshevSum, BombieriVinogradov.VaughanMeanValue.psiCharacterSum,
      hOne, mul_one, Complex.ofReal_sum, show Finset.Ioc 0 x = Finset.Icc 1 x by ext; simp; omega]
  rwa [eq] at h

private theorem euler_small (k : ℕ) :
    ∀ᶠ M : ℕ in atTop, ∀ q x : ℕ, 0 < q → (q:ℝ) ≤ log M ^ 20 →
      0 < x → x ≤ M → log q * log x / log 2 ≤ (M:ℝ)/log M^k/2 := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_gt_atTop 1), ht.eventually (small_log 20 1 one_pos),
    ht.eventually (small_log (k+2) (2 / log 2) (by positivity))] with M hM hq' hh
  have hp := log_pos hM
  have hs : sqrt M ≤ M := by rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩
  intro q x hq hqM hx hxM
  have hqq : (q:ℝ) ≤ M := hqM.trans ((by simpa using hq' : log M ^20 ≤ sqrt M).trans hs)
  have hxx : (x:ℝ) ≤ M := by exact_mod_cast hxM
  have hu := mul_le_mul (log_le_log (by positivity) hqq) (log_le_log (by positivity) hxx)
    (log_nonneg (by exact_mod_cast hx)) hp.le
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), le_div_iff₀ (by positivity)]
  calc
    _ ≤ log M * log M / log 2 * 2 * log M ^ k := by gcongr
    _ = 2 / log 2 * log M ^ (k+2) := by ring
    _ ≤ M := hh.trans hs

theorem sw_pr : ∀ᶠ M : ℕ in atTop, ∀ {q : ℕ} [NeZero q], (q:ℝ) ≤ Real.log M ^ 20 →
    ∀ x : ℕ, x ≤ M → ‖characterChebyshevSum x (1 : DirichletCharacter ℂ q) - (x:ℂ)‖ ≤
      (M:ℝ)/Real.log M^121 := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (prefix_psi 121), euler_small 121,
    ht.eventually (eventually_gt_atTop 1)] with M h1 h2 hM
  intro q inst hq x hx
  by_cases h : x = 0
  · subst x
    have hp := log_pos hM
    simp [characterChebyshevSum, BombieriVinogradov.VaughanMeanValue.psiCharacterSum]
    positivity
  have hh := dist_triangle (characterChebyshevSum x (1 : DirichletCharacter ℂ q)) (psi x : ℂ) (x:ℂ)
  simp only [dist_eq_norm] at hh
  refine hh.trans ?_
  have hp := (correction (q:=q) (Nat.pos_of_ne_zero h)).trans
    (h2 q x (NeZero.pos q) hq (Nat.pos_of_ne_zero h) hx)
  have hu := h1 x (by positivity) (by exact_mod_cast hx)
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  linarith

#print axioms sw_pr
end Q404


