import OtterEval
/-! The Euler derivative computes the mean of a tree decoration by a Cauchy product. -/
namespace Walsh.Otter
open PowerSeries
private lemma law_shift (G : PowerSeries ℝ) (n : ℕ) :
    coeff (n + 1) (X * G) = coeff n G := by
  simpa only [pow_one] using coeff_X_pow_mul G 1 n

private lemma law_euler (G : PowerSeries ℝ) (n : ℕ) :
    coeff n (X * derivative G) = (n : ℝ) * coeff n G := by
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [law_shift, coeff_derivative, Nat.cast_succ, mul_comm]

private lemma law_mean (a : ℝ) (F : PowerSeries ℝ) (h0 : coeff 0 F = 0)
    (hm : Summable (fun n : ℕ => (n : ℝ) * coeff n F))
    (hs : HasSum (fun n => coeff n (C a * X * subst F (exp ℝ))) 1) :
    HasSum (fun n : ℕ => (n : ℝ) * coeff n (C a * X * subst F (exp ℝ)))
      (1 + ∑' n : ℕ, (n : ℝ) * coeff n F) := by
  let P : PowerSeries ℝ := C a * X * subst F (exp ℝ)
  have hF : HasSubst F := HasSubst.of_constantCoeff_zero'
    (by rw [← coeff_zero_eq_constantCoeff]; exact h0)
  have hd : X * derivative P = P + (X * derivative F) * P := by
    unfold P
    rw [Derivation.leibniz, derivative_C_mul_X, derivative_subst hF, derivative_exp]
    simp only [smul_eq_mul]
    ring
  have hp : HasSum (fun n => coeff n P) 1 := hs
  have ht := hasSum_sum_range_mul_of_summable_norm hm.norm hp.summable.norm
  rw [hp.tsum_eq, mul_one] at ht
  have he (n : ℕ) : (n : ℝ) * coeff n P =
      coeff n P + ∑ k ∈ Finset.range (n+1), ((k : ℝ) * coeff k F) * coeff (n-k) P := by
    rw [← law_euler, hd, map_add, coeff_mul n (X * derivative F) P]
    simp_rw [law_euler]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l => ((k : ℝ) * coeff k F) * coeff l P)]
  change HasSum (fun n : ℕ => (n : ℝ) * coeff n P) _
  simp_rw [he]
  exact hp.add ht

private lemma law_value (a x y : ℝ) (F : PowerSeries ℝ) (h0 : coeff 0 F = 0)
    (hf : ∀ n, 0 ≤ coeff n F) (hx : 0 ≤ x)
    (hy : HasSum (fun n => coeff n F * x^n) y) :
    HasSum (fun n => coeff n (C a * X * subst F (exp ℝ)) * x^n)
      (a * x * Real.exp y) := by
  let P : PowerSeries ℝ := C a * X * subst F (exp ℝ)
  have ht : HasSum (fun n : ℕ => coeff (n+1) P * x^(n+1)) (a * x * Real.exp y) := by
    have he (n : ℕ) : coeff (n+1) P * x^(n+1) =
        a * x * (coeff n (subst F (exp ℝ)) * x^n) := by
      unfold P
      rw [mul_assoc, coeff_C_mul, law_shift, pow_succ]
      ring
    simp_rw [he]
    exact (eval_sum F hf h0 hx hy).mul_left _
  have h := (hasSum_nat_add_iff (f := fun n : ℕ => coeff n P * x^n) 1).mp ht
  simpa [P, coeff_zero_eq_constantCoeff] using h

theorem law (ρ : ℝ) (F : PowerSeries ℝ) (hρ : 0 < ρ) (h0 : coeff 0 F = 0)
    (hf : ∀ n, 0 ≤ coeff n F)
    (hx : ∃ x > (1 : ℝ), Summable (fun n => coeff n F * x^n))
    (hm : Summable (fun n : ℕ => (n : ℝ) * coeff n F))
    (hm1 : (∑' n : ℕ, (n : ℝ) * coeff n F) < 1)
    (hn : ρ * Real.exp (1 + ∑' n, coeff n F) = 1) :
    let P := C (ρ * Real.exp 1) * X * subst F (exp ℝ)
    (∀ n, 0 ≤ coeff n P) ∧ coeff 0 P = 0 ∧ HasSum (fun n => coeff n P) 1 ∧
    (∃ μ : ℝ, 1 ≤ μ ∧ μ < 2 ∧ HasSum (fun n : ℕ => (n : ℝ) * coeff n P) μ) ∧
    (∃ x > (1 : ℝ), Summable (fun n => coeff n P * x^n)) := by
  obtain ⟨x, hx, hs⟩ := hx
  have hs1 : Summable (fun n => coeff n F) :=
    hs.of_nonneg_of_le hf fun n => le_mul_of_one_le_right (hf n) (one_le_pow₀ hx.le)
  have hp : HasSum (fun n => coeff n (C (ρ * Real.exp 1) * X * subst F (exp ℝ))) 1 := by
    rw [Real.exp_add, ← mul_assoc] at hn
    have hsum : HasSum (fun n => coeff n F * (1 : ℝ)^n) (∑' n, coeff n F) := by
      simpa only [one_pow, mul_one] using hs1.hasSum
    simpa only [one_pow, mul_one, hn] using
      law_value (ρ * Real.exp 1) 1 _ F h0 hf zero_le_one hsum
  refine ⟨?_, by simp [coeff_zero_eq_constantCoeff], hp,
    ⟨_, ?_, ?_, law_mean _ _ h0 hm hp⟩,
    ⟨x, hx, (law_value _ x _ F h0 hf (by linarith) hs.hasSum).summable⟩⟩
  · intro n
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff]
    | succ n =>
      rw [mul_assoc, coeff_C_mul, law_shift]
      exact mul_nonneg (mul_nonneg hρ.le (Real.exp_pos _).le) (eval_nonneg F hf h0 n)
  · exact le_add_of_nonneg_right (tsum_nonneg fun n => mul_nonneg (Nat.cast_nonneg n) (hf n))
  · linarith

end Walsh.Otter
