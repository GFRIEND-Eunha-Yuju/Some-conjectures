import Mathlib

open Filter Topology
namespace Walsh

theorem shortDecay (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n)
    (hb : ∀ᶠ n : ℕ in atTop, u n * (1+(n:ℝ)^(-9/10:ℝ))^n ≤ 2) :
    Tendsto (fun n : ℕ => (n:ℝ)^(5/2:ℝ)*u n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(-1/2:ℝ) * (2*60^30)) atTop (𝓝 0) := by
    rw [show (-1/2:ℝ) = -(1/2) by ring]
    simpa using (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp
      tendsto_natCast_atTop_atTop).mul_const (2 * (60:ℝ)^30))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact Eventually.of_forall fun n => mul_nonneg (by positivity) (hu n)
  filter_upwards [hb, eventually_ge_atTop 60] with n hn h60
  have hpos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  let δ := (n:ℝ)^(-9/10:ℝ)
  have hd : 0 < δ := by unfold δ; positivity
  have he : (n:ℝ)^(1/10:ℝ) ≤ 60 * (1+δ)^(n/30) := by
    have hq : (n:ℝ) ≤ 60 * ((n/30:ℕ):ℝ) := by exact_mod_cast (show n ≤ 60*(n/30) by omega)
    calc
      _ = (n:ℝ) * δ := by
        unfold δ
        rw [show (1/10:ℝ) = 1 + (-9/10) by ring, Real.rpow_add hpos, Real.rpow_one]
      _ ≤ _ := by
        have H := one_add_mul_le_pow (show (-2:ℝ) ≤ δ by linarith) (n/30)
        nlinarith [mul_le_mul_of_nonneg_right hq hd.le]
  have hx : (n:ℝ)^(3:ℝ) ≤ 60^30 * (1+δ)^n := by
    calc
      _ = ((n:ℝ)^(1/10:ℝ))^30 := by
        rw [← Real.rpow_mul_natCast hpos.le]; norm_num
      _ ≤ (60 * (1+δ)^(n/30))^30 := pow_le_pow_left₀ (by positivity) he _
      _ ≤ _ := by
        rw [mul_pow, ← pow_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (by positivity)
  calc
    _ = (n:ℝ)^(-1/2:ℝ) * ((n:ℝ)^(3:ℝ) * u n) := by
      rw [show (5/2:ℝ) = -1/2 + 3 by ring, Real.rpow_add hpos, mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ 60^30 * (1+δ)^n * u n := mul_le_mul_of_nonneg_right hx (hu n)
        _ = (u n * (1+δ)^n)*60^30 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hn (by positivity)

theorem shortSmall (A : ℝ) (hA : 1 ≤ A) :
    ∀ᶠ n : ℕ in atTop, 4*A*((⌊(n:ℝ)^(2/5:ℝ)⌋₊ : ℝ)+1)^2*(n:ℝ)^(-9/10:ℝ) ≤ 1 := by
  have ht : Tendsto (fun n : ℕ => 16*A*(n:ℝ)^(-1/10:ℝ)) atTop (𝓝 0) := by
    rw [show (-1/10:ℝ) = -(1/10) by ring]
    simpa using (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/10)).comp
      tendsto_natCast_atTop_atTop).const_mul (16*A))
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)), eventually_ge_atTop 1] with n hn h1
  have h : (1:ℝ) ≤ n := by exact_mod_cast h1
  have hp : (0:ℝ) < n := by linarith
  have ha : 0 < A := by linarith
  have hfloor : (⌊(n:ℝ)^(2/5:ℝ)⌋₊ : ℝ)+1 ≤ 2*(n:ℝ)^(2/5:ℝ) := by
    linarith [Nat.floor_le (show 0 ≤ (n:ℝ)^(2/5:ℝ) by positivity),
      Real.one_le_rpow h (show (0:ℝ) ≤ 2/5 by norm_num)]
  calc
    _ ≤ 4*A*(2*(n:ℝ)^(2/5:ℝ))^2*(n:ℝ)^(-9/10:ℝ) := by gcongr
    _ = 16*A*(n:ℝ)^(-1/10:ℝ) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hp.le, mul_assoc (4*A),
          mul_assoc ((2:ℝ)^2), ← Real.rpow_add hp]
      norm_num
      ring
    _ ≤ _ := hn.le

end Walsh

