import Mathlib

namespace Smith

private theorem unit_sum_eq (x : ℂ) (hx : ‖x‖ = 1) (h : 2 ≤ ‖1+x‖) : x = 1 := by
  have hp := parallelogram_law_with_norm ℝ (1 : ℂ) x
  rw [norm_one, hx] at hp
  have hz : ‖(1:ℂ)-x‖ = 0 := by
    nlinarith [norm_nonneg ((1:ℂ)-x)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm

theorem joint_strict (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (b : ℕ) (hb : v ≠ u^b) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ z : ℂ, ‖z‖ = 1 → ‖1 + u*z + v*z^b‖ ≤ 3-δ := by
  have hn : (Metric.sphere (0:ℂ) 1).Nonempty := ⟨1, by simp⟩
  obtain ⟨z,hz,hm⟩ := (isCompact_sphere (0:ℂ) 1).exists_isMaxOn hn
    (f := fun w : ℂ => ‖1 + u*w + v*w^b‖) (by fun_prop)
  have he : ‖z‖ = 1 := by simpa using hz
  have h1 : ‖u*z‖ = 1 := by rw [norm_mul, hu, he, one_mul]
  have h2 : ‖v*z^b‖ = 1 := by rw [norm_mul, hv, norm_pow, he, one_pow, one_mul]
  have hs : ‖1 + u*z + v*z^b‖ < 3 := by
    by_contra! h
    have hu' := unit_sum_eq (u*z) h1 (by linarith [norm_add_le (1 + u*z) (v*z^b)])
    have hv' := unit_sum_eq (v*z^b) h2 (by
      rw [add_right_comm] at h
      linarith [norm_add_le (1 + v*z^b) (u*z)])
    apply hb
    have hnz : z ≠ 0 := by intro h0; simp [h0] at he
    apply mul_right_cancel₀ (pow_ne_zero b hnz)
    rw [hv', ← mul_pow, hu', one_pow]
  refine ⟨min (1/2) (3 - ‖1 + u*z + v*z^b‖), lt_min (by norm_num) (by linarith),
    lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
  intro w hw
  have hw' : w ∈ Metric.sphere (0:ℂ) 1 := by simpa using hw
  exact le_trans (hm hw') (by linarith [min_le_right (1/2:ℝ) (3 - ‖1 + u*z + v*z^b‖)])

#print axioms joint_strict
end Smith
