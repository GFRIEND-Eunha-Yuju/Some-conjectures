import Mathlib

/-!
Bound an integral trace coordinate by estimates at the embeddings.
The bound is uniform in the positive exponent of the extracted root.
-/

namespace Q472.Lattice.TraceBound

theorem bound {d : ℕ} (n : ℕ) (hn : 0 < n) (M B : ℕ) (hB : 1 ≤ B)
    (a b : Fin d → ℂ) (z : ℤ) (hz : (z : ℂ) = ∑ i, a i * b i)
    (ha : ∀ i, ‖a i‖ ≤ (M : ℝ)) (hb : ∀ i, ‖b i ^ n‖ ≤ (B : ℝ)) :
    z.natAbs ≤ d * M * B := by
  have root_bound (i : Fin d) : ‖b i‖ ≤ (B : ℝ) := by
    rcases le_total ‖b i‖ 1 with h | h
    · exact h.trans (by exact_mod_cast hB)
    · calc
        ‖b i‖ = ‖b i‖ ^ 1 := (pow_one _).symm
        _ ≤ ‖b i‖ ^ n := pow_le_pow_right₀ h hn
        _ = ‖b i ^ n‖ := (norm_pow _ _).symm
        _ ≤ (B : ℝ) := hb i
  have estimate : (z.natAbs : ℝ) ≤ (d : ℝ) * (M : ℝ) * (B : ℝ) := by
    calc
      (z.natAbs : ℝ) = ‖(z : ℂ)‖ := by
        rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
        rcases le_total 0 z with hp | hnz
        · have he : (z.natAbs : ℤ) = z := by omega
          rw [abs_of_nonneg (show 0 ≤ (z : ℝ) by exact_mod_cast hp),
            ← Int.cast_natCast, he]
        · have he : (z.natAbs : ℤ) = -z := by omega
          rw [abs_of_nonpos (show (z : ℝ) ≤ 0 by exact_mod_cast hnz),
            ← Int.cast_natCast, he, Int.cast_neg]
      _ = ‖∑ i, a i * b i‖ := by rw [hz]
      _ ≤ ∑ i, ‖a i * b i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin d, (M : ℝ) * (B : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul]
        exact mul_le_mul (ha i) (root_bound i) (norm_nonneg _) (Nat.cast_nonneg _)
      _ = (d : ℝ) * (M : ℝ) * (B : ℝ) := by simp [nsmul_eq_mul, mul_assoc]
  exact_mod_cast estimate

end Q472.Lattice.TraceBound
