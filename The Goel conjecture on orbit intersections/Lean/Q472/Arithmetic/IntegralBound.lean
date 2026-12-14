import Q472.Arithmetic.Natural

/-!
# Height from an integral numerator and a natural denominator

The only size data needed are a common upper bound for the denominator
and the complex embeddings of the numerator, and an upper bound for the
total archimedean weight. The resulting height bound is a natural number.
-/

namespace Q472.Arithmetic.IntegralBound

open NumberField

variable {K : Type*} [Field K] [NumberField K]

theorem numerator_le (y : 𝓞 K) (B : ℕ)
    (hy : ∀ σ : K →+* ℂ, ‖σ (y : K)‖ ≤ (B : ℝ)) :
    _root_.Height.logHeight₁ (y : K) ≤ (_root_.Height.totalWeight K : ℝ) * B := by
  have hfin (v : FinitePlace K) : Real.posLog (v (y : K)) = 0 := by
    apply (Real.posLog_eq_zero_iff _).mpr
    rw [← FinitePlace.norm_embedding_eq v, abs_of_nonneg (norm_nonneg _)]
    exact FinitePlace.norm_le_one K v.maximalIdeal y
  rw [NumberField.logHeight₁_eq]
  simp only [hfin, finsum_zero, add_zero]
  rw [NumberField.totalWeight_eq_sum_mult K, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  intro v _
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [← InfinitePlace.norm_embedding_eq v]
  change max 0 (Real.log ‖v.embedding (y : K)‖) ≤ (B : ℝ)
  refine max_le (Nat.cast_nonneg _) ?_
  rcases (norm_nonneg (v.embedding (y : K))).eq_or_lt with he | hp
  · rw [← he, Real.log_zero]
    exact Nat.cast_nonneg _
  · exact (Real.log_le_sub_one_of_pos hp).trans
      ((sub_le_self _ zero_le_one).trans (hy v.embedding))

theorem height_le (x : K) (y : 𝓞 K) (n B w : ℕ)
    (hw : _root_.Height.totalWeight K ≤ w) (hn : 0 < n) (hnB : n ≤ B)
    (he : (n : K) * x = (y : K))
    (hy : ∀ σ : K →+* ℂ, ‖σ (y : K)‖ ≤ (B : ℝ)) :
    _root_.Height.logHeight₁ x ≤ ((w * (2 * B + 2) : ℕ) : ℝ) := by
  have hn' : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hx : x = (y : K) * (n : K)⁻¹ := by
    rw [← he, mul_comm (n : K), mul_assoc, mul_inv_cancel₀ hn', mul_one]
  have hlog : Real.log ((n : ℝ) + 2) ≤ (B : ℝ) + 2 := by
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    exact (sub_le_self _ zero_le_one).trans (add_le_add (Nat.cast_le.mpr hnB) le_rfl)
  rw [hx]
  refine (_root_.Height.logHeight₁_mul_le _ _).trans ?_
  rw [_root_.Height.logHeight₁_inv]
  refine (add_le_add (numerator_le y B hy) (Natural.nat_le (K := K) n)).trans ?_
  rw [← mul_add]
  push_cast
  refine mul_le_mul (Nat.cast_le.mpr hw) ?_ ?_ (Nat.cast_nonneg _)
  · linarith only [hlog]
  · exact add_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
      linarith only [show 0 ≤ (n : ℝ) from Nat.cast_nonneg _]))

end Q472.Arithmetic.IntegralBound
