import GenusWordMass40
import GenusActiveFree40

/-! # Weighted tensor coordinates, with integral correction on each axis

The metric hypotheses are on the *letters*, not on their tensor powers. A
letter is not required to lie in any primary spectral space. The weight can
be that of a separating row of a mixed representative. All coefficient
estimates are for arbitrary linear combinations of distinct words.
-/
noncomputable section
open Filter Topology Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Positive.Active
open HodgeAdapter Deng Higgs.Plucker Deng.GradeDet PolyDisc
open Higgs.Plucker.GeneralSNC Higgs.Plucker.BaseGauge
namespace Deng.BoundaryMetric

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} (Q : Flag M) {κ η ι : Type} [Fintype κ] [Fintype η] [Fintype ι]
    [DecidableEq ι]

/-- Cancelling the separate weights makes a genuine unweighted inverse
estimate available to the Hilbert tensor argument. -/
theorem normalized_inverse (e : κ → V) (m : κ → ℝ) (hm : ∀ j, 0 < m j) {K : ℝ}
    (hK : 0 ≤ K) (hl : ∀ (u : κ → ℂ) (j : κ),
      m j * ‖u j‖ ≤ K * hodgeNorm Q (∑ i, u i • e i)) (u : κ → ℂ) :
    ‖u‖ ≤ K * hodgeNorm Q (∑ i, u i • (m i : ℂ)⁻¹ • e i) := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hK (Real.sqrt_nonneg _))).mpr fun j ↦ ?_
  have hh := hl (fun i ↦ u i * (m i : ℂ)⁻¹) j
  simp only [mul_smul] at hh
  rwa [norm_mul, norm_inv, Complex.norm_of_nonneg (hm j).le, mul_left_comm,
    mul_inv_cancel₀ (hm j).ne', mul_one] at hh

/-- Put the letter weights back after passing to arbitrary linear combinations
of a subfamily of words. The factor `c` may depend on the whole word. -/
theorem weighted_tensor_inverse (e : κ → V) (m : κ → ℝ) (hm : ∀ j, 0 < m j) {K : ℝ}
    (hK : 0 ≤ K) (hl : ∀ (u : κ → ℂ) (j : κ),
      m j * ‖u j‖ ≤ K * hodgeNorm Q (∑ i, u i • e i))
    (w : η ↪ (ι → κ)) (c u : η → ℂ) (j : η) :
    ‖c j‖ * (∏ i, m (w j i)) * ‖u j‖ ≤ K ^ Fintype.card ι * tensorHodgeNorm Q
      (∑ a, u a • c a • PiTensorProduct.tprod ℂ (fun i ↦ e (w a i))) := by
  let v (a : η) : ℂ := u a * c a * ∏ i, (m (w a i) : ℂ)
  have h := tensor_inverse Q (fun i ↦ (m i : ℂ)⁻¹ • e i) hK
    (normalized_inverse Q e m hm hK hl) w v
  have hv : ‖v j‖ = ‖c j‖ * (∏ i, m (w j i)) * ‖u j‖ := by
    simp only [v, norm_mul, norm_prod, Complex.norm_of_nonneg (hm _).le]
    ring
  rw [← hv]
  refine (norm_le_pi_norm v j).trans (h.trans_eq ?_)
  congr 2
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hp : ∏ i, (m (w a i) : ℂ) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
    Complex.ofReal_ne_zero.mpr (hm _).ne'
  rw [MultilinearMap.map_smul_univ, Finset.prod_inv_distrib]
  unfold v
  rw [mul_smul, smul_inv_smul₀ hp, mul_smul]

/-- Upper and lower bounds for the same corrected columns with a common
strict fractional margin, independent of the tensor coefficients. -/
theorem rounded_word_bounds {n : ℕ} (A : Finset (Fin n)) (χ : κ → Fin n → ℂ)
    (w : η ↪ (ι → κ)) :
    ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∀ (t : Cn n), (∀ a ∈ A, t a ≠ 0) →
      (∀ a ∈ A, ‖t a‖ ≤ 1) → ∀ (Q : Flag M) (e : κ → V) (K : ℝ), 0 ≤ K →
      (∀ i, hodgeNorm Q (e i) ≤ K * mass A (χ i) t) →
      (∀ (u : κ → ℂ) (j : κ), mass A (χ j) t * ‖u j‖ ≤
        K * hodgeNorm Q (∑ i, u i • e i)) →
      let v := fun j ↦ wordTwist A χ w t j • PiTensorProduct.tprod ℂ (fun i ↦ e (w j i))
      (∀ j, tensorHodgeNorm Q (v j) ≤ K ^ Fintype.card ι) ∧
      ∀ u : η → ℂ, ‖u‖ ≤ (K ^ Fintype.card ι / (∏ a ∈ A, ‖t a‖) ^ b) *
        tensorHodgeNorm Q (∑ j, u j • v j) := by
  obtain ⟨b,hb,hb',hbound⟩ := word_mass_bounds A χ w
  refine ⟨b,hb,hb',?_⟩
  intro t ht hu Q e K hK he hl v
  have hm (i : κ) : 0 < mass A (χ i) t := Finset.prod_pos fun a ha ↦
    Real.rpow_pos_of_pos (norm_pos_iff.mpr (ht a ha)) _
  have hr : 0 < (∏ a ∈ A, ‖t a‖) ^ b := Real.rpow_pos_of_pos
    (Finset.prod_pos fun a ha ↦ norm_pos_iff.mpr (ht a ha)) _
  constructor
  · intro j
    unfold v
    rw [tensorHodgeNorm_smul,tensorHodgeNorm_tprod]
    calc
      _ ≤ ‖wordTwist A χ w t j‖ * ∏ i, (K * mass A (χ (w j i)) t) :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ Real.sqrt_nonneg _)
          (fun i _ ↦ he (w j i))) (norm_nonneg _)
      _ = K ^ Fintype.card ι * (‖wordTwist A χ w t j‖ * ∏ i, mass A (χ (w j i)) t) := by
        rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,mul_left_comm]
      _ ≤ _ := mul_le_of_le_one_right (pow_nonneg hK _) (hbound t ht hu j).2
  · intro u
    rw [div_mul_eq_mul_div]
    apply (pi_norm_le_iff_of_nonneg (div_nonneg
      (mul_nonneg (pow_nonneg hK _) (norm_nonneg _)) hr.le)).mpr
    intro j
    rw [le_div_iff₀ hr,mul_comm]
    exact (mul_le_mul_of_nonneg_right (hbound t ht hu j).1 (norm_nonneg _)).trans
      (weighted_tensor_inverse Q e (fun i ↦ mass A (χ i) t) hm hK hl w
        (wordTwist A χ w t) u j)

end Deng.BoundaryMetric
end Positive.Active
