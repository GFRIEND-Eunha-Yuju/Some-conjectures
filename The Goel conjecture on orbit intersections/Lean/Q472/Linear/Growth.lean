import Mathlib

/-!
Section 3. After applying the two linear functionals to a matched pair of
Jordan blocks, their cross-evaluations have product one. This file gives
an explicit real cutoff for each index, followed by the common-threshold
version. To use the cutoff algorithmically one needs a complex embedding
of the coefficient field and upper bounds on the displayed real numbers.
-/

namespace Q472.Linear.Growth

open Polynomial

/-- A coefficient estimate for a polynomial of degree (d+1), using the
triangle inequality on the terms of degree at most (d). -/
theorem norm_eval_gt_of_coeff_bound (p : Polynomial ℂ) (d m : ℕ)
    (hd : p.natDegree = d + 1) (hm : 1 ≤ (m : ℝ))
    (B : ℝ) (hB : 0 ≤ B)
    (h : B + (∑ i ∈ Finset.range (d + 1), ‖p.coeff i‖) <
      ‖p.leadingCoeff‖ * (m : ℝ)) :
    B < ‖p.eval (m : ℂ)‖ := by
  have lowerTerms :
      ‖∑ i ∈ Finset.range (d + 1), p.coeff i * (m : ℂ) ^ i‖ ≤
        (∑ i ∈ Finset.range (d + 1), ‖p.coeff i‖) * (m : ℝ) ^ d := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro i hi
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (norm_nonneg _)
  have mainTerm :
      B + ‖∑ i ∈ Finset.range (d + 1), p.coeff i * (m : ℂ) ^ i‖ <
        ‖p.coeff (d + 1) * (m : ℂ) ^ (d + 1)‖ := by
    have hpow : 1 ≤ (m : ℝ) ^ d := one_le_pow₀ hm
    have hlead : p.coeff (d + 1) = p.leadingCoeff :=
      congrArg (fun i => p.coeff i) hd.symm
    rw [norm_mul, norm_pow, Complex.norm_natCast, hlead, pow_succ', ← mul_assoc]
    have hscaled := mul_lt_mul_of_pos_right h (lt_of_lt_of_le zero_lt_one hpow)
    rw [add_mul] at hscaled
    exact lt_of_le_of_lt (add_le_add (le_mul_of_one_le_right hB hpow) lowerTerms) hscaled
  have triangle (x y : ℂ) : ‖y‖ ≤ ‖x + y‖ + ‖x‖ := by
    have he : x + y - x = y := by abel
    simpa only [he] using norm_sub_le (x + y) x
  rw [Polynomial.eval_eq_sum_range, hd, Finset.sum_range_succ]
  exact lt_of_add_lt_add_right (mainTerm.trans_le (triangle _ _))

/-- In the constant case the reciprocal gives the only possible value
of the other factor. The maximum with one also covers two growing factors. -/
noncomputable def cutoff (p q : Polynomial ℂ) : ℝ :=
  max 1 ((max 1 ‖(q.eval 0)⁻¹‖ + ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖) /
    ‖p.leadingCoeff‖)

theorem constant_or_large (p q : Polynomial ℂ) (m : ℕ)
    (hm : cutoff p q < (m : ℝ)) :
    p = C (p.eval 0) ∨ max 1 ‖(q.eval 0)⁻¹‖ < ‖p.eval (m : ℂ)‖ := by
  cases hd : p.natDegree with
  | zero =>
    left
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.eval_C]
  | succ d =>
    right
    have hp : p ≠ 0 := by
      intro he
      simp [he] at hd
    have hlead : 0 < ‖p.leadingCoeff‖ :=
      norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp)
    unfold cutoff at hm
    obtain ⟨hm₁, hm₂⟩ := max_lt_iff.mp hm
    have h := (div_lt_iff₀ hlead).mp hm₂
    rw [hd, mul_comm (m : ℝ)] at h
    exact norm_eval_gt_of_coeff_bound p d m hd hm₁.le _
      (le_trans zero_le_one (le_max_left _ _)) h

private theorem left_constant (p q : Polynomial ℂ) (m n : ℕ)
    (hm : cutoff p q < (m : ℝ)) (hn : cutoff q p < (n : ℝ))
    (he : p.eval (m : ℂ) * q.eval (n : ℂ) = 1) :
    p = C (p.eval 0) := by
  rcases constant_or_large p q m hm with hp | hp
  · exact hp
  exfalso
  rcases constant_or_large q p n hn with hq | hq
  · rw [hq, Polynomial.eval_C] at he
    have hne : q.eval 0 ≠ 0 := by
      intro hz
      simp [hz] at he
    have heval : p.eval (m : ℂ) = (q.eval 0)⁻¹ := by
      rw [← one_div]
      exact (eq_div_iff hne).mpr he
    rw [heval] at hp
    exact (not_lt_of_ge (le_max_right _ _)) hp
  · have hpm : 1 < ‖p.eval (m : ℂ)‖ := (le_max_left _ _).trans_lt hp
    have hqn : 1 < ‖q.eval (n : ℂ)‖ := (le_max_left _ _).trans_lt hq
    have hmul : 1 < ‖p.eval (m : ℂ) * q.eval (n : ℂ)‖ := by
      rw [norm_mul]
      exact hpm.trans_le (le_mul_of_one_le_right (norm_nonneg _) hqn.le)
    rw [he, norm_one] at hmul
    exact lt_irrefl _ hmul

theorem constant_of_eval_mul_eq_one (p q : Polynomial ℂ) (m n : ℕ)
    (hm : cutoff p q < (m : ℝ)) (hn : cutoff q p < (n : ℝ))
    (he : p.eval (m : ℂ) * q.eval (n : ℂ) = 1) :
    p = C (p.eval 0) ∧ q = C (q.eval 0) := by
  exact ⟨left_constant p q m n hm hn he,
    left_constant q p n m hn hm ((mul_comm _ _).trans he)⟩

theorem eventually_constant_of_eval_mul_eq_one (p q : Polynomial ℂ) :
    ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
      p.eval (m : ℂ) * q.eval (n : ℂ) = 1 →
      p = C (p.eval 0) ∧ q = C (q.eval 0) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (cutoff p q) (cutoff q p))
  obtain ⟨hp, hq⟩ := max_lt_iff.mp hN
  refine ⟨N, ?_⟩
  intro m n hm hn he
  exact constant_of_eval_mul_eq_one p q m n
    (hp.trans_le (Nat.cast_le.mpr hm)) (hq.trans_le (Nat.cast_le.mpr hn)) he

end Q472.Linear.Growth
