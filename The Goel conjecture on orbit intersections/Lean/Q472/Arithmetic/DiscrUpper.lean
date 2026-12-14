import Mathlib

/-!
An integer upper bound for a rational discriminant from simultaneous
complex embedding bounds. The elements need not be linearly independent.
-/

namespace Q472.Arithmetic.DiscrUpper

private theorem product_bound {ι : Type*} (s : Finset ι) (f : ι → ℂ) (B : ℕ)
    (hf : ∀ i, ‖f i‖ ≤ (B : ℝ)) :
    (∏ i ∈ s, ‖f i‖) ≤ ∏ _i ∈ s, (B : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact mul_le_mul (hf i) ih
      (Finset.prod_nonneg fun j _ => norm_nonneg (f j)) (Nat.cast_nonneg B)

private theorem det_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (B : ℕ)
    (hA : ∀ i j, ‖A i j‖ ≤ (B : ℝ)) :
    ‖A.det‖ ≤ ((n.factorial * B ^ n : ℕ) : ℝ) := by
  rw [Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), (B : ℝ) ^ n := by
      refine Finset.sum_le_sum fun σ _ => ?_
      have hp : ‖∏ i, A (σ i) i‖ ≤ (B : ℝ) ^ n := by
        rw [norm_prod]
        calc
          _ ≤ ∏ _i : Fin n, (B : ℝ) :=
            product_bound Finset.univ (fun i => A (σ i) i) B (fun i => hA (σ i) i)
          _ = _ := by simp
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
        simpa [hs] using hp
    _ = _ := by simp [Fintype.card_perm, nsmul_eq_mul]

theorem bound {K : Type*} [Field K] [NumberField K] {n : ℕ} (y : Fin n → K)
    (hd : Module.finrank ℚ K = n) (B : ℕ)
    (hy : ∀ i (σ : K →+* ℂ), ‖σ (y i)‖ ≤ (B : ℝ)) :
    |(Algebra.discr ℚ y : ℝ)| ≤ (((n.factorial * B ^ n) ^ 2 : ℕ) : ℝ) := by
  classical
  have hc : Fintype.card (K →ₐ[ℚ] ℂ) = n := by rw [AlgHom.card, hd]
  let e : Fin n ≃ (K →ₐ[ℚ] ℂ) := (Fintype.equivFinOfCardEq hc).symm
  have hdet := det_bound (Algebra.embeddingsMatrixReindex ℚ ℂ y e) B
    (fun i j => hy i (e j).toRingHom)
  calc
    |(Algebra.discr ℚ y : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.discr ℚ y)‖ :=
      (Complex.norm_ratCast _).symm
    _ = ‖(Algebra.embeddingsMatrixReindex ℚ ℂ y e).det‖ ^ 2 := by
      rw [Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ y e, norm_pow]
    _ ≤ _ := by
      rw [Nat.cast_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hdet 2

end Q472.Arithmetic.DiscrUpper
