import DengGradeNorm
noncomputable section
open Module PiTensorProduct
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 350000
namespace Positive.Active.Deng.GradeDet
open Higgs.Plucker TensorBlocks GriffithsPower
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    {M : Model V} {N : Model W} {Q B : Flag M} {R C : Flag N} {e : V ≃ₗ[ℂ] W}
    {p : ℤ} {d : ℤ → ℕ} {l : ℕ}

/-! # Weighted norms, including the top step and zero ranks

The adjacent quotient is multiplied by the square of the absolute value
of the adapted-frame change. The terminal empty determinant contributes
one, so the product is precisely the positive-step metric. -/

variable {k : ℤ} {r : ↥(Finset.Ioc 0 k) → ℕ}

private theorem graphGram_top (ht : M.hi = k) : ‖(graphGram B Q (k+1)).det‖ = 1 := by
  let : IsEmpty (Fin (stepRank B (k+1))) := Fin.isEmpty_iff.mpr (by
    rw [← ht, stepRank, B.pos.bot]; simp)
  rw [Matrix.det_isEmpty, norm_one]

theorem tailMetric_quotient (hl : M.lo = 0) (ht : M.hi = k) (hk : 0 ≤ k) (hb : Q ∈ B.hood) :
    tailMetric B Q = ∏ i ∈ Finset.Ioc 0 k,
      (‖(graphGram B Q i).det‖ / ‖(graphGram B Q (i+1)).det‖) ^ i.toNat := by
  rw [tailMetric, hl, ht, norm_prod, weighted_quotient_product
    (fun i ↦ ‖(graphGram B Q i).det‖)
    (fun i ↦ ‖(graphGram B Q i).det‖ / ‖(graphGram B Q (i+1)).det‖) hk
    (fun i _ ↦ (div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (graphGram_det_ne hb (i+1)))).symm),
    graphGram_top ht, one_pow, mul_one]

theorem weighted_gram (hl : M.lo = 0) (ht : M.hi = k) (hk : 0 ≤ k) (hb : Q ∈ B.hood)
    (db : ∀ i, d i = stepRank B i) (g : Frames Q r) (o : Orders d r) :
    (∏ i : ↥(Finset.Ioc 0 k), (gradeGram (g i)).det.re ^ weight (Finset.Ioc 0 k) i) =
      ‖scale hb db g o‖ ^ 2 * tailMetric B Q := by
  rw [scale, norm_prod, ← Finset.prod_pow, tailMetric_quotient hl ht hk hb,
    ← Finset.prod_coe_sort (Finset.Ioc 0 k) (fun i ↦
      (‖(graphGram B Q i).det‖ / ‖(graphGram B Q (i+1)).det‖) ^ i.toNat), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [gradeGram_det_scaleAt hb db (g i) (o i), mul_pow, norm_pow, pow_right_comm]

/-- Correct for the norm of the alternating operator as well as for the
non-adapted graph bases. This is the genuine tensor Hodge metric. -/
theorem corrected_hodge_sq (n : ℕ) (hl : M.lo = 0) (ht : M.hi = k) (hk : 0 ≤ k) (hb : Q ∈ B.hood)
    (db : ∀ i, d i = stepRank B i) (g : Frames Q r) (o : Orders d r) :
    tensorHodgeNorm Q (blockScale (sizeAt n (weight (Finset.Ioc 0 k)) r) •
      corrected n hb db g o) ^ 2 = tailMetric B Q ^ n := by
  rw [corrected, smul_comm, ← normalizedGradedVector_eq_smul, tensorHodgeNorm_smul, mul_pow,
    tensorHodgeNorm_sq_normalizedGradedVector, weighted_gram hl ht hk hb db g o, norm_pow,
    norm_inv, pow_right_comm, inv_pow, ← mul_pow, inv_mul_cancel_left₀
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (scale_ne hb db g o)))]

/-- Length of any multiple in the positive graph frame. -/
theorem corrected_hodge_mul (n : ℕ) (hl : M.lo = 0) (ht : M.hi = k) (hk : 0 ≤ k) (hb : Q ∈ B.hood)
    (db : ∀ i, d i = stepRank B i) (g : Frames Q r) (o : Orders d r) (z : ℂ) :
    tensorHodgeNorm Q (blockScale (sizeAt n (weight (Finset.Ioc 0 k)) r) •
      z • corrected n hb db g o) ^ 2 = ‖z‖ ^ 2 * tailMetric B Q ^ n := by
  rw [smul_comm, tensorHodgeNorm_smul, mul_pow, corrected_hodge_sq n hl ht hk hb db g o]

end Positive.Active.Deng.GradeDet
end
