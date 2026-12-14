import Mathlib

/-! Q476, Section 3. Termination of the search for a step satisfying (2).
The input from geometry consists of positive integral degrees and the
strict gap between the limit of their roots and the topological degree. -/

open Filter Topology

namespace Q476.GeomRatio

/-- For every fixed factor, the doubled degree eventually exceeds that factor
times the degree at the original index and the topological degree to that index. -/
theorem eventually_degree_dominates (d : ℕ → ℝ) (δ dyn C : ℝ)
    (hd : ∀ n, 0 < d n) (hδ : 0 < δ) (hgap : δ < dyn)
    (hroot : Tendsto (fun n : ℕ => d n ^ ((n : ℝ)⁻¹)) atTop (𝓝 dyn)) :
    ∀ᶠ k : ℕ in atTop, C * δ ^ k * d k < d (2 * k) := by
  obtain ⟨γ, hγ, hγdyn⟩ := exists_between hgap
  have hdouble : Tendsto (fun k : ℕ => 2 * k) atTop atTop := by
    refine tendsto_atTop.2 fun N => ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    change N ≤ 2 * k
    omega
  have hlim : Tendsto
      (fun k : ℕ => (d (2 * k) ^ (((2 * k : ℕ) : ℝ)⁻¹)) ^ 2 -
        γ * d k ^ ((k : ℝ)⁻¹)) atTop (𝓝 (dyn ^ 2 - γ * dyn)) :=
    ((hroot.comp hdouble).pow 2).sub (hroot.const_mul γ)
  have hpos : 0 < dyn ^ 2 - γ * dyn := by
    rw [sq, sub_pos]
    exact mul_lt_mul_of_pos_right hγdyn (hδ.trans hgap)
  have hscale := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hδ).2 hγ)
  filter_upwards [eventually_gt_atTop (0 : ℕ), hlim.eventually_const_lt hpos,
    hscale.eventually_gt_atTop C] with k hk hcomp hlarge
  have hpow := pow_le_pow_left₀
    (mul_nonneg (hδ.trans hγ).le (Real.rpow_nonneg (hd k).le _))
    (sub_pos.mp hcomp).le k
  rw [mul_pow, Real.rpow_inv_natCast_pow (hd k).le hk.ne', ← pow_mul,
    Real.rpow_inv_natCast_pow (hd (2 * k)).le (by omega)] at hpow
  rw [div_pow, lt_div_iff₀ (pow_pos hδ k)] at hlarge
  exact (mul_lt_mul_of_pos_right hlarge (hd k)).trans_le hpow

/-- Inequality (2) with the coefficient 4δ^k + 2 from the height recurrence. -/
theorem exists_search_step (d : ℕ → ℝ) (δ Hsq dyn : ℝ)
    (hd : ∀ n, 1 ≤ d n) (hδ : 1 ≤ δ) (hH : 0 ≤ Hsq) (hgap : δ < dyn)
    (hroot : Tendsto (fun n : ℕ => d n ^ ((n : ℝ)⁻¹)) atTop (𝓝 dyn)) :
    ∃ k : ℕ, 0 < k ∧ 0 < d (2 * k) - 2 * (4 * δ ^ k + 2) * d k +
      (δ ^ k - (4 * δ ^ k + 2) - 1 / 2) * Hsq := by
  have hgrowth := eventually_degree_dominates d δ dyn (12 + 6 * Hsq)
    (fun n => zero_lt_one.trans_le (hd n)) (zero_lt_one.trans_le hδ) hgap hroot
  obtain ⟨k, hk, hlarge⟩ := ((eventually_gt_atTop (0 : ℕ)).and hgrowth).exists
  refine ⟨k, hk, ?_⟩
  have hb : 1 ≤ δ ^ k := one_le_pow₀ hδ
  linarith only [hlarge, hH,
    mul_nonneg (sub_nonneg.mpr hb) (zero_le_one.trans (hd k)),
    mul_nonneg (sub_nonneg.mpr hb) hH,
    mul_nonneg (mul_nonneg (zero_le_one.trans hb) (sub_nonneg.mpr (hd k))) hH]

/-- Clear the denominator and move all subtractions across the inequality. -/
theorem exists_nat_search_step (d : ℕ → ℕ) (δ Hsq : ℕ) (dyn : ℝ)
    (hd : ∀ n, 1 ≤ d n) (hδ : 1 ≤ δ) (hgap : (δ : ℝ) < dyn)
    (hroot : Tendsto (fun n : ℕ => (d n : ℝ) ^ ((n : ℝ)⁻¹)) atTop (𝓝 dyn)) :
    ∃ k : ℕ, 0 < k ∧ 4 * (4 * δ ^ k + 2) * d k + (6 * δ ^ k + 5) * Hsq <
      2 * d (2 * k) := by
  obtain ⟨k, hk, htest⟩ := exists_search_step (fun n => (d n : ℝ)) δ Hsq dyn
    (fun n => by exact_mod_cast hd n) (by exact_mod_cast hδ)
    (Nat.cast_nonneg Hsq) hgap hroot
  refine ⟨k, hk, ?_⟩
  have hreal : 4 * (4 * (δ : ℝ) ^ k + 2) * d k +
      (6 * (δ : ℝ) ^ k + 5) * Hsq < 2 * (d (2 * k) : ℝ) := by
    linarith only [htest]
  exact_mod_cast hreal

/-- The search uses only natural number operations on the supplied degrees.
The limiting dynamical degree occurs only in the proof of termination. -/
def firstStep (d : ℕ → ℕ) (δ Hsq : ℕ)
    (hd : ∀ n, 1 ≤ d n) (hδ : 1 ≤ δ)
    (hlimit : ∃ dyn : ℝ, (δ : ℝ) < dyn ∧
      Tendsto (fun n : ℕ => (d n : ℝ) ^ ((n : ℝ)⁻¹)) atTop (𝓝 dyn)) :
    { k : ℕ // 0 < k ∧ 4 * (4 * δ ^ k + 2) * d k + (6 * δ ^ k + 5) * Hsq <
      2 * d (2 * k) } := by
  have hex : ∃ k : ℕ, 0 < k ∧ 4 * (4 * δ ^ k + 2) * d k +
      (6 * δ ^ k + 5) * Hsq < 2 * d (2 * k) := by
    obtain ⟨dyn, hgap, hroot⟩ := hlimit
    exact exists_nat_search_step d δ Hsq dyn hd hδ hgap hroot
  exact ⟨Nat.find hex, Nat.find_spec hex⟩

/-- A successful integer test gives the real strict inequality (2). -/
theorem real_test_of_nat (b Hsq d₁ d₂ : ℕ)
    (h : 4 * (4 * b + 2) * d₁ + (6 * b + 5) * Hsq < 2 * d₂) :
    0 < (d₂ : ℝ) - 2 * (4 * (b : ℝ) + 2) * d₁ +
      ((b : ℝ) - (4 * (b : ℝ) + 2) - 1 / 2) * Hsq := by
  have hreal : 4 * (4 * (b : ℝ) + 2) * d₁ +
      (6 * (b : ℝ) + 5) * Hsq < 2 * (d₂ : ℝ) := by
    exact_mod_cast h
  linarith only [hreal]

end Q476.GeomRatio
