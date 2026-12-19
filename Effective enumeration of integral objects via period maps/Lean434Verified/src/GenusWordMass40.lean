import GenusAllRank40

/-! # Axiswise integral correction of tensor word masses -/
noncomputable section
open OAI.NumberTheory.Transcendence.Analytic
set_option autoImplicit false

namespace Positive.Active.Deng.BoundaryMetric
open Positive.Active.Higgs.Plucker.GeneralSNC

variable {n : ℕ} {κ η ι : Type} [Fintype ι]

/-- Remove the integral part of the whole word's weight on each boundary axis. -/
def wordTwist (A : Finset (Fin n)) (χ : κ → Fin n → ℂ) (w : η ↪ (ι → κ))
    (t : Cn n) (j : η) : ℂ :=
  ∏ a ∈ A, t a ^ (-⌊∑ i, weight (χ (w j i) a)⌋ : ℤ)

/-- After the correction, precisely the fractional part remains on each axis. -/
theorem word_mass_eq (A : Finset (Fin n)) (χ : κ → Fin n → ℂ) (w : η ↪ (ι → κ))
    (t : Cn n) (ht : ∀ a ∈ A, t a ≠ 0) (j : η) :
    ‖wordTwist A χ w t j‖ * (∏ i, mass A (χ (w j i)) t) =
      ∏ a ∈ A, ‖t a‖ ^ Int.fract (∑ i, weight (χ (w j i) a)) := by
  unfold wordTwist mass
  rw [norm_prod, Finset.prod_comm, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a ha ↦ ?_
  have hp : 0 < ‖t a‖ := norm_pos_iff.mpr (ht a ha)
  rw [norm_zpow, zpow_neg, ← Real.rpow_intCast, Int.fract, Real.rpow_sub hp,
    Real.rpow_sum_of_pos hp, div_eq_mul_inv, mul_comm]

variable [Fintype η]

/-- One exponent strictly below one works for every word, including when the
family of words or the set of boundary axes is empty. -/
theorem word_mass_bounds (A : Finset (Fin n)) (χ : κ → Fin n → ℂ) (w : η ↪ (ι → κ)) :
    ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∀ t : Cn n, (∀ i ∈ A, t i ≠ 0) →
      (∀ i ∈ A, ‖t i‖ ≤ 1) → ∀ j : η,
      (∏ i ∈ A, ‖t i‖) ^ b ≤ ‖wordTwist A χ w t j‖ * (∏ i, mass A (χ (w j i)) t) ∧
      ‖wordTwist A χ w t j‖ * (∏ i, mass A (χ (w j i)) t) ≤ 1 := by
  classical
  let r (p : η × Fin n) := Int.fract (∑ i, weight (χ (w p.1 i) p.2))
  let S : Finset ℝ := insert 0 (Finset.univ.image r)
  have h0 : 0 ∈ S := Finset.mem_insert_self _ _
  obtain ⟨b, hb, hmax⟩ := S.exists_max_image id ⟨0, h0⟩
  refine ⟨b, hmax _ h0, ?_, ?_⟩
  · rcases Finset.mem_insert.mp hb with rfl | hb
    · exact one_pos
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hb
      exact Int.fract_lt_one _
  intro t ht hu j
  rw [word_mass_eq A χ w t ht j, ← Real.finsetProd_rpow A (fun i ↦ ‖t i‖)
    (fun i _ ↦ norm_nonneg _)]
  constructor
  · refine Finset.prod_le_prod₀ (fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun a ha ↦ ?_
    have hr : r (j, a) ≤ b := hmax _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨(j, a), Finset.mem_univ _, rfl⟩))
    exact Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr (ht a ha)) (hu a ha) hr
  · refine le_trans (b := ∏ _a ∈ A, (1 : ℝ)) ?_ (by simp)
    refine Finset.prod_le_prod₀ (fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun a ha ↦ ?_
    exact Real.rpow_le_one (norm_nonneg _) (hu a ha) (Int.fract_nonneg _)

end Positive.Active.Deng.BoundaryMetric
