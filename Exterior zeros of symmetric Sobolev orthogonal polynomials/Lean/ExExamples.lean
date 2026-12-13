import ExIntegral

open Polynomial
namespace Q411
noncomputable section

private theorem orth_of_tests {g h : ℝ} {n : ℕ} {p : ℝ[X]}
    (bound : p.natDegree ≤ n) (leading : p.coeff n = 1)
    (tests : ∀ j : ℕ, j < n → sob g h p (X ^ j) = 0) : Orth g h n p := by
  have deg := natDegree_eq_of_le_of_coeff_ne_zero bound (by rw [leading]; exact one_ne_zero)
  refine ⟨?_, deg, ?_⟩
  · rw [Monic, leadingCoeff, deg, leading]
  · intro q hq
    have zero : sob g h p 0 = 0 := by
      simpa using sob_smul_right g h 0 p (0 : ℝ[X])
    have aux (s : Finset ℕ) (hs : ∀ i ∈ s, i < n) :
        sob g h p (∑ i ∈ s, C (q.coeff i) * X ^ i) = 0 := by
      induction s using Finset.induction_on with
      | empty => simpa using zero
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi, sob_add_right, ← smul_eq_C_mul, sob_smul_right,
          tests i (hs i (by simp)), ih (by intro j hj; exact hs j (by simp [hj])),
          mul_zero, zero_add]
    have he := aux (Finset.range (q.natDegree + 1)) (by
      intro i hi
      exact lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hq)
    rwa [← q.as_sum_range_C_mul_X_pow] at he

def cubic (c : ℝ) : ℝ[X] := X ^ 3 + (-c) • (X ^ 1 : ℝ[X])
def quartic : ℝ[X] :=
  X ^ 4 + (-270 / 175 : ℝ) • (X ^ 2 : ℝ[X]) + (87 / 175 : ℝ) • (X ^ 0 : ℝ[X])
def quintic : ℝ[X] :=
  X ^ 5 + (-65870 / 34839 : ℝ) • (X ^ 3 : ℝ[X]) + (30375 / 34839 : ℝ) • (X ^ 1 : ℝ[X])

theorem eval_cubic (c x : ℝ) : (cubic c).eval x = x^3 - c*x := by
  simp [cubic, sub_eq_add_neg]
theorem eval_quartic (x : ℝ) : quartic.eval x = x^4 - 270/175*x^2 + 87/175 := by
  simp [quartic, sub_eq_add_neg, neg_div]
theorem eval_quintic (x : ℝ) : quintic.eval x = x^5 - 65870/34839*x^3 + 30375/34839*x := by
  simp [quintic, sub_eq_add_neg, neg_div]

theorem cubic_formula (g h : ℝ) (hg : 0 ≤ g) (hh : 0 < h) :
    Orth g h 3 (cubic ((1/5 + 2*g + 6*h)/(1/3 + 2*g + 2*h))) := by
  unfold cubic
  apply orth_of_tests
  · compute_degree!
  · simp only [coeff_add, smul_eq_C_mul, coeff_C_mul, coeff_X_pow]; norm_num
  · intro j hj
    have pos : 0 < 1/3 + 2*g + 2*h := by positivity
    interval_cases j <;> simp only [sob_add_left, sob_smul_left, sob_X_pow] <;>
      norm_num [Nat.even_iff]
    field_simp
    ring

theorem unnormalized_identity (p q : ℝ[X]) :
    (∫ x in (-1 : ℝ)..1, p.eval x * q.eval x) +
      (1/30 : ℝ) * ((derivative p).eval 1 * (derivative q).eval 1 +
      (derivative p).eval (-1) * (derivative q).eval (-1)) =
    2 * sob 0 (1/60) p q := by
  unfold sob
  ring

theorem cubic_orth : Orth 0 (1/60) 3 (cubic (9/11)) := by
  unfold cubic
  apply orth_of_tests
  · compute_degree!
  · simp only [coeff_add, smul_eq_C_mul, coeff_C_mul, coeff_X_pow]; norm_num
  · intro j hj
    interval_cases j <;> simp only [sob_add_left, sob_smul_left, sob_X_pow] <;>
      norm_num [Nat.even_iff]

theorem second_cubic_orth : Orth 2 (1/20) 3 (cubic (135/133)) := by
  unfold cubic
  apply orth_of_tests
  · compute_degree!
  · simp only [coeff_add, smul_eq_C_mul, coeff_C_mul, coeff_X_pow]; norm_num
  · intro j hj
    interval_cases j <;> simp only [sob_add_left, sob_smul_left, sob_X_pow] <;>
      norm_num [Nat.even_iff]

theorem quartic_orth : Orth 2 (1/20) 4 quartic := by
  unfold quartic
  apply orth_of_tests
  · compute_degree!
  · simp only [coeff_add, smul_eq_C_mul, coeff_C_mul, coeff_X_pow]; norm_num
  · intro j hj
    interval_cases j <;> simp only [sob_add_left, sob_smul_left, sob_X_pow] <;>
      norm_num [Nat.even_iff]

theorem quintic_orth : Orth 2 (1/20) 5 quintic := by
  unfold quintic
  apply orth_of_tests
  · compute_degree!
  · simp only [coeff_add, smul_eq_C_mul, coeff_C_mul, coeff_X_pow]; norm_num
  · intro j hj
    interval_cases j <;> simp only [sob_add_left, sob_smul_left, sob_X_pow] <;>
      norm_num [Nat.even_iff]

end
end Q411
