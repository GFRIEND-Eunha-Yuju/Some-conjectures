import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean

namespace Q478.Arith

open Filter Polynomial

/-- The input is eventual agreement of the section dimension with a
polynomial of degree n. Its sign at natural arguments follows from agreement. -/
theorem hilbert_lower_bound (h : ℕ → ℕ) (P : Polynomial ℝ) {n : ℕ}
    (hd : P.degree = (n : WithBot ℕ))
    (he : ∀ᶠ k : ℕ in atTop, P.eval (k : ℝ) = (h k : ℝ)) :
    ∃ c k₀ : ℕ, 0 < c ∧ ∀ k ≥ k₀, k ^ n ≤ c * h k := by
  have hdeg : ((X : Polynomial ℝ) ^ n).degree ≤ P.degree := by
    rw [degree_X_pow, hd]
  obtain ⟨b, hb⟩ := (Polynomial.isBigO_atTop_of_degree_le _ _ hdeg).bound
  obtain ⟨c, hc⟩ := exists_nat_gt (max b 0)
  have hcpos : 0 < (c : ℝ) := lt_of_le_of_lt (le_max_right b 0) hc
  have hbc : b ≤ (c : ℝ) := (le_max_left b 0).trans hc.le
  have ht : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 ((ht.eventually hb).and he)
  refine ⟨c, k₀, by exact_mod_cast hcpos, ?_⟩
  intro k hk
  obtain ⟨hbound, heval⟩ := hk₀ k hk
  rw [eval_pow, eval_X, heval, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg k) n),
    abs_of_nonneg (Nat.cast_nonneg (h k))] at hbound
  have hreal := hbound.trans (mul_le_mul_of_nonneg_right hbc (Nat.cast_nonneg (h k)))
  exact_mod_cast hreal

end Q478.Arith
