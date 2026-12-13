import Mathlib

open Filter Topology
namespace Walsh

-- A single dyadic block suffices, avoiding integral asymptotics.
theorem tail_deficit (r : ℕ → ℝ) (ρ : ℝ) (hr : ∀ k, 0 ≤ r k) (hp : 0 < ρ)
    (hs : HasSum (fun k => r k * ρ^k) 1)
    (hl : ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, c / (k : ℝ)^(3/2 : ℝ) ≤ r k * ρ^k) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ x : ℝ in atTop,
    (∑' k, r k * (ρ * Real.exp (-1 / x))^k) ≤ 1 - d / x^(1/2:ℝ) := by
  obtain ⟨c, hc, h⟩ := hl
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have he : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  refine ⟨c / (4:ℝ)^(3/2:ℝ) * (1 - Real.exp (-1)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (N:ℝ)] with x hx hNx
  have xp : 0 < x := by linarith
  let M := ⌈x⌉₊
  have hM : x ≤ (M:ℝ) := Nat.le_ceil x
  have hm : (M:ℝ) < x + 1 := Nat.ceil_lt_add_one xp.le
  let a (k : ℕ) := r k * ρ^k
  let b (k : ℕ) := r k * (ρ * Real.exp (-1 / x))^k
  have hb (k : ℕ) : b k = a k * Real.exp (k * (-1/x)) := by
    simp only [a, b, mul_pow, Real.exp_nat_mul, mul_assoc]
  have ha (k : ℕ) : 0 ≤ a k := mul_nonneg (hr k) (pow_nonneg hp.le k)
  have hab (k : ℕ) : b k ≤ a k := by
    rw [hb]
    exact mul_le_of_le_one_right (ha k) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (div_nonpos_of_nonpos_of_nonneg (by norm_num) xp.le)))
  have sb : Summable b := Summable.of_nonneg_of_le
    (fun k => by rw [hb]; exact mul_nonneg (ha k) (Real.exp_pos _).le) hab hs.summable
  have sa : Summable a := hs.summable
  have sub : HasSum (fun k => a k - b k) (1 - ∑' k, b k) := hs.sub sb.hasSum
  change (∑' k, b k) ≤ _
  rw [le_sub_comm]
  calc
    _ = x * (c / (4*x)^(3/2:ℝ) * (1 - Real.exp (-1))) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) xp.le,
        show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add xp, Real.rpow_one]
      field_simp
    _ ≤ (M:ℝ) * (c / (4*x)^(3/2:ℝ) * (1 - Real.exp (-1))) :=
      mul_le_mul_of_nonneg_right hM (by positivity)
    _ = ∑ _k ∈ Finset.Ico M (2*M), c / (4*x)^(3/2:ℝ) * (1 - Real.exp (-1)) := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, show 2*M-M=M by omega]
    _ ≤ ∑ k ∈ Finset.Ico M (2*M), (a k - b k) := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hk
      have hlo : (M:ℝ) ≤ k := by exact_mod_cast h1
      have hhi : (k:ℝ) < 2*(M:ℝ) := by exact_mod_cast h2
      have hlk : x ≤ (k:ℝ) := hM.trans hlo
      have hkpos := xp.trans_le hlk
      have hkn : N ≤ k := by exact_mod_cast hNx.trans hlk
      rw [hb, ← mul_one_sub]
      apply mul_le_mul _ _ he.le (ha k)
      · exact (div_le_div_of_nonneg_left hc.le (by positivity : 0 < (k:ℝ)^(3/2:ℝ))
          (Real.rpow_le_rpow (by positivity) (show (k:ℝ) ≤ 4*x by linarith) (by norm_num))).trans (hN k hkn)
      · apply sub_le_sub_left
        apply Real.exp_le_exp.mpr
        rw [← mul_div_assoc, div_le_iff₀ xp]
        linarith
    _ ≤ 1 - ∑' k, b k := by
      rw [← sub.tsum_eq]
      exact sub.summable.sum_le_tsum _ (fun k _ => sub_nonneg.mpr (hab k))

end Walsh
