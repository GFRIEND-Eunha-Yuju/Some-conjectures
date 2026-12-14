import Mathlib

open Filter

namespace Q475

variable {ι : Type} {n r s : ℕ}

theorem generator_norm_bound (m : ι → (Fin n → ℤ) →ₗ[ℤ] (Fin r → ℤ))
    (g : Fin s → Fin n → ℤ) (a : Fin s → ℤ) (i : ι) :
    ‖m i (∑ k, a k • g k)‖ ≤ (∑ k, ‖a k‖) * ‖fun k => m i (g k)‖ := by
  rw [map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro k _
  rw [map_smul]
  exact (norm_zsmul_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun j => m i (g j)) k) (norm_nonneg _))

theorem int_vector_norm_le_smul {a : ℤ} (ha : a ≠ 0) (v : Fin r → ℤ) :
    ‖v‖ ≤ ‖a • v‖ := by
  have h1 : 1 ≤ ‖a‖ := by
    have h : (1 : ℤ) ≤ |a| := by
      have hpos := abs_pos.mpr ha
      omega
    rw [Int.norm_eq_abs]
    exact_mod_cast h
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
  calc
    ‖v j‖ ≤ ‖a‖ * ‖v j‖ := le_mul_of_one_le_left (norm_nonneg _) h1
    _ = ‖(a • v) j‖ := by
      simp only [Pi.smul_apply, smul_eq_mul, Int.norm_eq_abs, Int.cast_mul, abs_mul]
    _ ≤ ‖a • v‖ := norm_le_pi_norm _ _

theorem log_bound_eventually_half {F : Filter ι} {H : ι → ℝ}
    (hH : Tendsto H F atTop) (C : ℝ) :
    ∀ᶠ i in F, C * Real.log (2 + H i) ≤ H i / 2 := by
  have ht : Tendsto (fun i => 2 + H i) F atTop := by
    exact tendsto_atTop_mono (fun i => le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)) hH
  have hb := (Real.isLittleO_log_id_atTop.const_mul_left C).bound
    (show (0 : ℝ) < 1 / 4 by norm_num)
  filter_upwards [ht.eventually hb, hH.eventually (eventually_ge_atTop 2)] with i hi h2
  change ‖C * Real.log (2 + H i)‖ ≤ (1 / 4 : ℝ) * ‖2 + H i‖ at hi
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ 2 + H i by linarith)] at hi
  exact (le_abs_self _).trans (hi.trans (by linarith))

def logGrowthSubmodule (F : Filter ι) (m : ι → (Fin n → ℤ) →ₗ[ℤ] (Fin r → ℤ))
    (L : Submodule ℤ (Fin n → ℤ)) (H : ι → ℝ) : Submodule ℤ (Fin n → ℤ) where
  carrier := {v | v ∈ L ∧ ∃ C : ℝ, ∀ᶠ i in F, ‖m i v‖ ≤ C * Real.log (2 + H i)}
  zero_mem' := ⟨L.zero_mem, 0, Eventually.of_forall fun i => by simp⟩
  add_mem' := by
    rintro u v ⟨hu, C, hC⟩ ⟨hv, D, hD⟩
    refine ⟨L.add_mem hu hv, C + D, ?_⟩
    filter_upwards [hC, hD] with i hCi hDi
    rw [map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add hCi hDi)
  smul_mem' := by
    rintro a u ⟨hu, C, hC⟩
    refine ⟨L.smul_mem a hu, ‖a‖ * C, ?_⟩
    filter_upwards [hC] with i hi
    rw [map_smul, mul_assoc]
    exact (norm_zsmul_le _ _).trans (mul_le_mul_of_nonneg_left hi (norm_nonneg _))

end Q475
