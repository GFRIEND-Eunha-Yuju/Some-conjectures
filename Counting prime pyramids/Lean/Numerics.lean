import Mathlib

open Real Filter Asymptotics

namespace Q404

private theorem factorialAbsorb (k : ℕ) (H W : ℝ) (hH : H + 4 ≤ k)
    (hw : 0 ≤ W) (hw' : exp 2 * W ≤ k) :
    4 * (exp H * W ^ k) ≤ k.factorial := by
  have hfac := Real.pow_div_factorial_le_exp (k : ℝ) (by positivity) k
  have he : 4 * exp H ≤ exp k := by
    calc
      _ ≤ exp 4 * exp H := by
        gcongr
        linarith [Real.add_one_le_exp (4 : ℝ)]
      _ ≤ exp k := by rw [← exp_add, exp_le_exp]; linarith
  apply le_of_mul_le_mul_left _ (exp_pos (k : ℝ))
  calc
    _ = exp k * (4 * exp H) * W ^ k := by ring
    _ ≤ exp k * exp k * W ^ k := by gcongr
    _ = (exp 2 * W)^k := by
      rw [mul_pow, ← exp_nat_mul, ← exp_add]
      ring_nf
    _ ≤ (k : ℝ)^k := by gcongr
    _ ≤ _ := (div_le_iff₀ (by positivity)).mp hfac

private theorem largePowers :
    ∀ᶠ N : ℕ in atTop, log N ^ 46 ≤ (N : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop 46 (by norm_num : (0 : ℝ) < 1)).bound
    (by norm_num : (0 : ℝ) < 1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with N hn
  rw [show (46 : ℝ) = (↑(46:ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hn
  simpa only [Real.norm_eq_abs, Real.rpow_one, one_mul, Nat.abs_cast,
    abs_of_nonneg (show 0 ≤ log N ^ 46 by positivity)] using hn

private theorem giant {L : ℝ} (hL : 256 ≤ L) {a b : ℕ} (hab : a < b) :
    256*L^a ≤ L^b := by
  have hl : 1 ≤ L := by linarith
  calc
    _ ≤ L * L^a := by gcongr
    _ = L^(a+1) := by ring
    _ ≤ L^b := pow_le_pow_right₀ hl hab

theorem numerics : ∀ᶠ N : ℕ in atTop, ∀ (m : ℕ) (D : ℝ), m ≤ N →
    (N : ℝ)/(2*log N) < D → D ≤ N →
    let r := ⌊D/8⌋₊
    let k := ⌊log N ^ 12⌋₊
    let J := ⌊log N ^ 9⌋₊
    0 < r ∧ 8*(r:ℝ) ≤ D ∧ 8*(↑(k*J : ℕ):ℝ) ≤ D ∧
      (m : ℝ)*(1+log r)/r ≤ N/log N ^ 2 ∧
      4 * (exp (((↑(k*J : ℕ):ℝ)^2 + m*(1+log r))/r) *
        ((J:ℝ) * (m*(2/D))) ^ k) ≤ k.factorial := by
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 256), largePowers,
    ht.eventually (eventually_ge_atTop (8*exp 2)), eventually_gt_atTop 0]
    with N hL hN hL' hn
  intro m D hm hd hu r k J
  let L := log N
  change 256 ≤ L at hL
  change 8 * exp 2 ≤ L at hL'
  have h1 : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  have hnp : 0 < (N : ℝ) := by positivity
  have hmn : (m : ℝ) ≤ N := by exact_mod_cast hm
  have hbig : ∀ a : ℕ, a < 46 → 256*L^a ≤ N := fun a ha => (giant hL ha).trans hN
  have hd' : (N : ℝ) < D * (2*L) := (div_lt_iff₀ (by positivity : 0 < 2*L)).mp hd
  have h16 : 16 ≤ D := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 2*L)
    linarith [hbig 1 (by decide)]
  have hdp : 0 < D := by linarith
  have hr := Nat.floor_le (show 0 ≤ D/8 by positivity)
  change (r : ℝ) ≤ D/8 at hr
  have hr' : D/8 < (r : ℝ)+1 := Nat.lt_floor_add_one _
  have hrr : D ≤ 16*(r:ℝ) := by linarith
  have hrp : 0 < (r:ℝ) := by linarith
  have hnr : (N : ℝ) ≤ 32 * L * r := by nlinarith [mul_le_mul_of_nonneg_right hrr hp.le]
  have hk : (k : ℝ) ≤ L^12 := Nat.floor_le (by positivity)
  have hk' : L^12 < (k : ℝ)+1 := Nat.lt_floor_add_one _
  have hj : (J : ℝ) ≤ L^9 := Nat.floor_le (by positivity)
  have hkj : (↑(k*J : ℕ):ℝ) ≤ L^21 := by
    rw [Nat.cast_mul, show L^21 = L^12*L^9 by ring]
    gcongr
  have hmax : (↑(k*J : ℕ):ℝ)^2 ≤ N := by
    calc
      _ ≤ (L^21)^2 := by gcongr
      _ = L^42 := by ring
      _ ≤ N := by linarith [hbig 42 (by decide), show 0 ≤ L^42 by positivity]
  have hlog : log r ≤ L := Real.log_le_log hrp (by linarith)
  have hexp : ((↑(k*J : ℕ):ℝ)^2 + m*(1+log r))/r ≤ 96 * L^2 := by
    rw [div_le_iff₀ hrp]
    calc
      _ ≤ N + (N:ℝ)*(1+L) := by
        exact add_le_add hmax ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hlog)
          (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right hmn (by positivity)))
      _ ≤ N*(3*L) := by nlinarith
      _ ≤ (32*L*r)*(3*L) := by gcongr
      _ = _ := by ring
  refine ⟨by exact_mod_cast hrp, by linarith, ?_, ?_, ?_⟩
  · apply le_of_mul_le_mul_right _ (by positivity : 0 < 2*L)
    calc
      _ ≤ 8*L^21*(2*L) := by gcongr
      _ ≤ N := by linarith [hbig 22 (by decide), show 0 ≤ L^22 by positivity]
      _ ≤ _ := hd'.le
  · calc
      _ ≤ ((↑(k*J : ℕ):ℝ)^2 + m*(1+log r))/r := by
        gcongr
        exact le_add_of_nonneg_left (sq_nonneg _)
      _ ≤ 96 * L^2 := hexp
      _ ≤ _ := by
        rw [le_div_iff₀ (show 0 < L^2 by positivity)]
        linarith [hbig 4 (by decide), show 0 ≤ L^4 by positivity]
  · apply factorialAbsorb
    · linarith [giant hL (by decide : 2 < 12), show 1 ≤ L^2 by nlinarith]
    · positivity
    · have hmb : (m:ℝ)*(2/D) ≤ 4*L := by
        rw [← mul_div_assoc, div_le_iff₀ hdp]
        linarith
      calc
        _ ≤ exp 2 * (L^9 * (4*L)) := by gcongr
        _ = (8 * exp 2) * L^10 / 2 := by ring
        _ ≤ L * L^10 / 2 := by gcongr
        _ ≤ k := by linarith [giant hL (by decide : 11 < 12), one_le_pow₀ h1 (n := 11)]

end Q404

#print axioms Q404.numerics



