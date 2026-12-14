import Mathlib

/-! Explicit coefficient bounds for the height of the elliptic addition and
subtraction map. The lower estimate uses the degree-four identities for
the three coordinates, including the inverse discriminant factor. -/

namespace Q476.CurveAddSubBound

open WeierstrassCurve Height

variable {K : Type*} [Field K] [AdmissibleAbsValues K] (W : Affine K) [W.IsElliptic]

/-- A coefficient expression for the error, independent of the input point.
The second term includes the three summands in each recovery identity. -/
noncomputable def bound : ℝ :=
  max (Real.log (max (mulHeightBound (addSubMap W)) 1))
    (Real.log ((Nat.card (Fin 3) : ℝ) ^ totalWeight K *
      max (mulHeightBound (fun ij : Fin 3 × Fin 3 =>
        MvPolynomial.C (↑W.Δ'⁻¹ : K) * addSubMapCoeff W ij)) 1))

theorem bound_nonneg : 0 ≤ bound W := by
  unfold bound
  exact le_trans (Real.log_nonneg (le_max_right _ _)) (le_max_left _ _)

/-- Uniform two-sided height estimate with no existential constant. -/
theorem abs_error (x : Fin 3 → K) :
    |logHeight (fun i => (addSubMap W i).eval x) - 2 * logHeight x| ≤ bound W := by
  have upper := logHeight_eval_le (isHomogeneous_addSubMap W) x
  have lower := logHeight_eval_ge (N := 2)
    (q := fun ij : Fin 3 × Fin 3 =>
      MvPolynomial.C (↑W.Δ'⁻¹ : K) * addSubMapCoeff W ij)
    (fun ij => (isHomogeneous_addSubMapCoeff W ij).C_mul ↑W.Δ'⁻¹)
    (addSubMap W) (x := x) (addSubMapCoeff_condition W x)
  simp only [Nat.cast_ofNat] at upper lower
  unfold bound
  refine abs_sub_le_iff.mpr ⟨le_trans ?_ (le_max_left _ _), le_trans ?_ (le_max_right _ _)⟩
  · exact sub_le_iff_le_add.mpr upper
  · linarith only [lower]

/-- To use a rational bound it suffices to enclose the two coefficient
terms separately. No exact comparison of two logarithms is needed. -/
theorem abs_error_of_enclosures (B : ℚ)
    (upper : Real.log (max (mulHeightBound (addSubMap W)) 1) ≤ (B : ℝ))
    (lower : Real.log ((Nat.card (Fin 3) : ℝ) ^ totalWeight K *
      max (mulHeightBound (fun ij : Fin 3 × Fin 3 =>
        MvPolynomial.C (↑W.Δ'⁻¹ : K) * addSubMapCoeff W ij)) 1) ≤ (B : ℝ))
    (x : Fin 3 → K) :
    |logHeight (fun i => (addSubMap W i).eval x) - 2 * logHeight x| ≤ (B : ℝ) :=
  (abs_error W x).trans (max_le upper lower)

end Q476.CurveAddSubBound
