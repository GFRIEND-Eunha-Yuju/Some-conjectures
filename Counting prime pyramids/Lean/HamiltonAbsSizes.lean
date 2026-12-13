import Mathlib

namespace Q404
theorem hamiltonSizes (n d : ℕ) (ν τ γ : ℝ) (hν : 0 < ν) (hτ : ν ≤ τ)
    (hγ : τ ≤ γ / 16) (hg : γ < 1) (hd : 8 ≤ d)
    (hn : 10^8 * (d:ℝ)^2 * ν⁻¹^6 * Real.log n^2 ≤ n) (hn' : 3 ≤ n) :
    ∃ m k : ℕ, 8 * ((d:ℝ) + 2 * Real.log n) ≤ γ^2 * m ∧
      2 * (2 * (m:ℝ) + 1) ≤ γ * n ∧ 1 ≤ (k:ℝ)*ν ∧
      1000*((k:ℝ)+2)^2 * (m+1) < ν*n := by
  have hνγ : ν ≤ γ := by linarith
  have hx : 1 ≤ ν⁻¹ := (one_le_inv₀ hν).mpr (by linarith)
  have hd' : (8:ℝ) ≤ d := by exact_mod_cast hd
  have hn3 : (3:ℝ) ≤ n := by exact_mod_cast hn'
  have hl : 1 ≤ Real.log n := (Real.le_log_iff_exp_le (by linarith : (0:ℝ) < n)).mpr
    (Real.exp_one_lt_three.le.trans hn3)
  let D := (d:ℝ) * Real.log n
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le (by linarith) hl
  have hD' : 1 ≤ D * ν⁻¹^2 := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hx)
  let m := ⌈24 * D * ν⁻¹^2⌉₊
  let k := ⌈ν⁻¹⌉₊
  have hm : 24 * D * ν⁻¹^2 ≤ m := Nat.le_ceil _
  have hmp : (m:ℝ) + 1 ≤ 26 * D * ν⁻¹^2 := by
    have hh : (m:ℝ) < 24 * D * ν⁻¹^2 + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hkp : (k:ℝ) + 2 ≤ 4 * ν⁻¹ := by
    have hh : (k:ℝ) < ν⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have big : 1000*((k:ℝ)+2)^2 * (m+1) < ν*n := by
    apply (inv_mul_lt_iff₀ hν).mp
    calc
      _ ≤ ν⁻¹ * (1000*(4*ν⁻¹)^2 * (26*D*ν⁻¹^2)) := by gcongr
      _ = 416000 * (D * ν⁻¹^5) := by ring
      _ < 10^8 * (D * ν⁻¹^5) := by gcongr; norm_num
      _ ≤ 10^8 * (D * ν⁻¹^5) * (D * ν⁻¹) :=
        le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hD hx)
      _ = 10^8 * (d:ℝ)^2 * ν⁻¹^6 * Real.log n^2 := by unfold D; ring
      _ ≤ _ := hn
  refine ⟨m,k,?_,?_,?_,big⟩
  · calc
      _ ≤ 24 * D := by unfold D; nlinarith
      _ = ν^2 * (24 * D * ν⁻¹^2) := by field_simp
      _ ≤ _ := by gcongr
  · have h : 4 * ((m:ℝ)+1) ≤ 1000*((k:ℝ)+2)^2 * (m+1) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    linarith [mul_le_mul_of_nonneg_right hνγ (Nat.cast_nonneg (α := ℝ) n)]
  · calc
      1 = ν⁻¹ * ν := (inv_mul_cancel₀ hν.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hν.le
end Q404

