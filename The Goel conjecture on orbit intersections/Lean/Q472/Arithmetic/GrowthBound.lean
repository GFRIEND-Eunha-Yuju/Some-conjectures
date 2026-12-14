import Q472.Arithmetic.Tail

/-!
An integer bound for the growth test in Section 4. The degree and the
coefficient bounds are supplied before the indices are searched. Inversion
at zero in the field lets the same estimate cover zero polynomials.
-/

namespace Q472.Arithmetic.GrowthBound

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]

theorem growth_le (σ : K →+* ℂ) (p q : I → J → Polynomial K) {B d : ℕ}
    (hB : 1 ≤ B)
    (hd : ∀ i j, (p i j).natDegree ≤ d)
    (hp : ∀ i j k, ‖σ ((p i j).coeff k)‖ ≤ (B : ℝ))
    (hpinv : ∀ i j k, ‖(σ ((p i j).coeff k))⁻¹‖ ≤ (B : ℝ))
    (hqinv : ∀ i j k, ‖(σ ((q i j).coeff k))⁻¹‖ ≤ (B : ℝ)) :
    Tail.growth σ p q ≤ (B + d * B) * B := by
  unfold Tail.growth
  refine Finset.sup_le ?_
  rintro ⟨i, j⟩ _
  apply Nat.ceil_le.mpr
  have hB' : 1 ≤ (B : ℝ) := by exact_mod_cast hB
  have hdeg : ((p i j).map σ).natDegree ≤ d := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [Polynomial.coeff_map, Polynomial.natDegree_le_iff_coeff_eq_zero.mp (hd i j) k hk,
      map_zero]
  simp only [Linear.Growth.cutoff, Nat.cast_mul, Nat.cast_add]
  refine max_le (one_le_mul_of_one_le_of_one_le
    (hB'.trans (le_add_of_nonneg_right (by positivity))) hB') ?_
  rw [div_eq_mul_inv, ← norm_inv]
  refine mul_le_mul (add_le_add ?_ ?_) ?_ (norm_nonneg _) (by positivity)
  · refine max_le hB' ?_
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
    exact hqinv i j 0
  · calc
      _ ≤ ∑ _k ∈ Finset.range ((p i j).map σ).natDegree, (B : ℝ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [Polynomial.coeff_map]
        exact hp i j k
      _ = (((p i j).map σ).natDegree : ℝ) * (B : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (d : ℝ) * (B : ℝ) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdeg) (Nat.cast_nonneg _)
  · rw [Polynomial.leadingCoeff, Polynomial.coeff_map]
    exact hpinv i j _

end Q472.Arithmetic.GrowthBound
