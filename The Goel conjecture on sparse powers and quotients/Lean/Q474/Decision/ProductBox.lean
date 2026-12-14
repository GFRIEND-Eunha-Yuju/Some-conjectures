import Q474.Decision.TracePacking

namespace Q474.Decision

variable {K ι : Type*} [Field K] [Fintype ι]

theorem scaled_product_integral {x : ι → K} {D M : ℕ} (hx : ∀ i, IsIntegral ℤ ((D : K) * x i))
    (hM : 0 < M) (e : ι → ℕ) (he : ∀ i, e i ≤ M) {y : K}
    (hy : y ^ M = ∏ i, x i ^ e i) :
    IsIntegral ℤ (((D ^ Fintype.card ι : ℕ) : K) * y) := by
  have hi : IsIntegral ℤ (D : K) := by
    simpa using (isIntegral_algebraMap (R := ℤ) (A := K) (x := (D : ℤ)))
  apply IsIntegral.of_pow hM
  rw [Nat.cast_pow, mul_pow, hy, pow_right_comm]
  have hc : ((D : K) ^ M) ^ Fintype.card ι = ∏ _i : ι, (D : K) ^ M := by simp
  rw [hc, ← Finset.prod_mul_distrib]
  change _ ∈ integralClosure ℤ K
  apply Subalgebra.prod_mem
  intro i _
  have h := (hi.pow (M - e i)).mul ((hx i).pow (e i))
  rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (he i)] at h
  exact h

theorem scaled_product_bound {x : ι → K} {A M : ℕ} (hA : 1 ≤ A)
    (hx : ∀ i, ∀ σ : K →+* ℂ, ‖σ (x i)‖ ≤ (A : ℝ))
    (hM : 0 < M) (e : ι → ℕ) (he : ∀ i, e i ≤ M) {y : K}
    (hy : y ^ M = ∏ i, x i ^ e i) (σ : K →+* ℂ) :
    ‖σ y‖ ≤ ((A ^ Fintype.card ι : ℕ) : ℝ) := by
  have ht (i : ι) : ‖σ (x i)‖ ^ e i ≤ (A : ℝ) ^ M :=
    (pow_le_pow_left₀ (norm_nonneg _) (hx i σ) _).trans
      (pow_le_pow_right₀ (by exact_mod_cast hA) (he i))
  by_contra! h
  have hl := pow_lt_pow_left₀ h (by positivity) hM.ne'
  rw [← norm_pow, ← map_pow, hy, map_prod, norm_prod, Nat.cast_pow, pow_right_comm] at hl
  have hu := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => pow_nonneg (norm_nonneg (σ (x i))) (e i)) (fun i _ => ht i)
  simp only [map_pow, norm_pow] at hl
  rw [Finset.prod_const, Finset.card_univ] at hu
  exact hl.not_ge hu

end Q474.Decision
