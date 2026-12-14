import Mathlib
import Q476.GeomRatio

/-! The quadratic coefficients for the spaces of multidegrees m(b,1,1)
and m(b,1+q,1) differ by b(q(S+2d)+q²S/2).  We compare this difference
times the number of middle coordinates with the smaller coefficient. -/

open Filter Topology

namespace Q476.GeomKernelRatio

theorem eventually_degree_ge_power (d : ℕ → ℝ) (δ dyn : ℝ)
    (hd : ∀ n, 1 ≤ d n) (hδ : 1 ≤ δ) (hgap : δ < dyn)
    (hroot : Tendsto (fun n : ℕ => d n ^ ((n : ℝ)⁻¹)) atTop (𝓝 dyn)) :
    ∀ᶠ k : ℕ in atTop, δ ^ k ≤ d k := by
  filter_upwards [eventually_gt_atTop (0 : ℕ), hroot.eventually_const_lt hgap]
    with k hk hlt
  have hpow := pow_le_pow_left₀ (zero_le_one.trans hδ) hlt.le k
  rwa [Real.rpow_inv_natCast_pow (zero_le_one.trans (hd k)) hk.ne'] at hpow

/-- Twice the increase divided by b is bounded by a constant times b d. -/
theorem increase_bound (b Hsq d q : ℝ) (hb : 1 ≤ b) (hH : 0 ≤ Hsq)
    (hd : b ≤ d) (hq : q = 4 * b + 2 + 1) :
    q * (q + 2) * Hsq + 4 * q * d ≤ (63 * Hsq + 28) * b * d := by
  have hleft : q ≤ 7 * b := by linarith only [hb, hq]
  have hright : q + 2 ≤ 9 * d := by linarith only [hb, hq, hd]
  have hproduct := mul_le_mul hleft hright
    (by linarith only [hb, hq] : 0 ≤ q + 2) (by linarith only [hb] : 0 ≤ 7 * b)
  linarith only [mul_le_mul_of_nonneg_right hproduct hH,
    mul_le_mul_of_nonneg_right hleft (zero_le_one.trans (hb.trans hd))]

/-- An exact test with the common factor b and the denominator 2 removed. -/
theorem eventually_kernel_test (d : ℕ → ℝ) (δ Hsq J dyn : ℝ)
    (hd : ∀ n, 1 ≤ d n) (hδ : 1 ≤ δ) (hH : 0 ≤ Hsq) (hJ : 0 ≤ J)
    (hgap : δ < dyn)
    (hroot : Tendsto (fun n : ℕ => d n ^ ((n : ℝ)⁻¹)) atTop (𝓝 dyn)) :
    ∀ᶠ k : ℕ in atTop,
      J * ((4 * δ ^ k + 2 + 1) * (4 * δ ^ k + 2 + 1 + 2) * Hsq +
        4 * (4 * δ ^ k + 2 + 1) * d k) <
      (2 * δ ^ k + 1) * Hsq + 4 * d k + 2 * d (2 * k) := by
  have hgrowth := GeomRatio.eventually_degree_dominates d δ dyn
    (J * (63 * Hsq + 28) / 2) (fun n => zero_lt_one.trans_le (hd n))
    (zero_lt_one.trans_le hδ) hgap hroot
  filter_upwards [eventually_degree_ge_power d δ dyn hd hδ hgap hroot, hgrowth]
    with k hdegree hlarge
  have hb : 1 ≤ δ ^ k := one_le_pow₀ hδ
  have hbound := increase_bound (δ ^ k) Hsq (d k) (4 * δ ^ k + 2 + 1)
    hb hH hdegree rfl
  have hbase : 0 ≤ 2 * δ ^ k + 1 := by linarith only [hb]
  linarith only [mul_le_mul_of_nonneg_left hbound hJ, hlarge,
    mul_nonneg hbase hH, hd k]

/-- Restore b and the factor 1/2 to get the strict coefficient gap. -/
theorem gap_of_test (b Hsq J d₁ d₂ q : ℝ) (hb : 0 < b)
    (h : J * (q * (q + 2) * Hsq + 4 * q * d₁) <
      (2 * b + 1) * Hsq + 4 * d₁ + 2 * d₂) :
    J * (b * (q * (Hsq + 2 * d₁) + q ^ 2 * Hsq / 2)) <
      b * ((b + 1 / 2) * Hsq + 2 * d₁ + d₂) := by
  linarith only [mul_lt_mul_of_pos_left h hb]

theorem exists_kernel_step (d : ℕ → ℝ) (δ Hsq J dyn : ℝ)
    (hd : ∀ n, 1 ≤ d n) (hδ : 1 ≤ δ) (hH : 0 ≤ Hsq) (hJ : 0 ≤ J)
    (hgap : δ < dyn)
    (hroot : Tendsto (fun n : ℕ => d n ^ ((n : ℝ)⁻¹)) atTop (𝓝 dyn)) :
    ∃ k : ℕ, 0 < k ∧
      J * (δ ^ k * ((4 * δ ^ k + 2 + 1) * (Hsq + 2 * d k) +
        (4 * δ ^ k + 2 + 1) ^ 2 * Hsq / 2)) <
      δ ^ k * ((δ ^ k + 1 / 2) * Hsq + 2 * d k + d (2 * k)) := by
  have ht := eventually_kernel_test d δ Hsq J dyn hd hδ hH hJ hgap hroot
  obtain ⟨k, hk, h⟩ := ((eventually_gt_atTop (0 : ℕ)).and ht).exists
  exact ⟨k, hk, gap_of_test (δ ^ k) Hsq J (d k) (d (2 * k)) (4 * δ ^ k + 2 + 1)
    (pow_pos (zero_lt_one.trans_le hδ) k) h⟩

theorem exists_nat_kernel_step (d : ℕ → ℕ) (δ Hsq J : ℕ) (dyn : ℝ)
    (hd : ∀ n, 1 ≤ d n) (hδ : 1 ≤ δ) (hgap : (δ : ℝ) < dyn)
    (hroot : Tendsto (fun n : ℕ => (d n : ℝ) ^ ((n : ℝ)⁻¹)) atTop (𝓝 dyn)) :
    ∃ k : ℕ, 0 < k ∧
      J * ((4 * δ ^ k + 2 + 1) * (4 * δ ^ k + 2 + 1 + 2) * Hsq +
        4 * (4 * δ ^ k + 2 + 1) * d k) <
      (2 * δ ^ k + 1) * Hsq + 4 * d k + 2 * d (2 * k) := by
  have ht := eventually_kernel_test (fun n => (d n : ℝ)) δ Hsq J dyn
    (fun n => by exact_mod_cast hd n) (by exact_mod_cast hδ)
    (Nat.cast_nonneg Hsq) (Nat.cast_nonneg J) hgap hroot
  obtain ⟨k, hk, h⟩ := ((eventually_gt_atTop (0 : ℕ)).and ht).exists
  refine ⟨k, hk, ?_⟩
  exact_mod_cast h

/-- The test performed by the search uses only natural numbers. -/
def firstStep (d : ℕ → ℕ) (δ Hsq J : ℕ) (hd : ∀ n, 1 ≤ d n) (hδ : 1 ≤ δ)
    (hlimit : ∃ dyn : ℝ, (δ : ℝ) < dyn ∧
      Tendsto (fun n : ℕ => (d n : ℝ) ^ ((n : ℝ)⁻¹)) atTop (𝓝 dyn)) :
    { k : ℕ // 0 < k ∧
      J * ((4 * δ ^ k + 2 + 1) * (4 * δ ^ k + 2 + 1 + 2) * Hsq +
        4 * (4 * δ ^ k + 2 + 1) * d k) <
      (2 * δ ^ k + 1) * Hsq + 4 * d k + 2 * d (2 * k) } := by
  have hex : ∃ k : ℕ, 0 < k ∧
      J * ((4 * δ ^ k + 2 + 1) * (4 * δ ^ k + 2 + 1 + 2) * Hsq +
        4 * (4 * δ ^ k + 2 + 1) * d k) <
      (2 * δ ^ k + 1) * Hsq + 4 * d k + 2 * d (2 * k) := by
    obtain ⟨dyn, hgap, hroot⟩ := hlimit
    exact exists_nat_kernel_step d δ Hsq J dyn hd hδ hgap hroot
  exact ⟨Nat.find hex, Nat.find_spec hex⟩

theorem real_test_of_nat (b Hsq J d₁ d₂ : ℕ) (hb : 1 ≤ b)
    (h : J * ((4 * b + 2 + 1) * (4 * b + 2 + 1 + 2) * Hsq +
      4 * (4 * b + 2 + 1) * d₁) < (2 * b + 1) * Hsq + 4 * d₁ + 2 * d₂) :
    (J : ℝ) * ((b : ℝ) * ((4 * (b : ℝ) + 2 + 1) * ((Hsq : ℝ) + 2 * d₁) +
      (4 * (b : ℝ) + 2 + 1) ^ 2 * Hsq / 2)) <
    (b : ℝ) * (((b : ℝ) + 1 / 2) * Hsq + 2 * (d₁ : ℝ) + d₂) := by
  refine gap_of_test b Hsq J d₁ d₂ (4 * (b : ℝ) + 2 + 1) ?_ ?_
  · exact_mod_cast (show 0 < b from hb)
  · exact_mod_cast h

end Q476.GeomKernelRatio
