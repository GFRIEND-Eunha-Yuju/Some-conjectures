import DengTensorMetric
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # One alternating block of the Hodge tensor metric in Deng (3.8)

The signed sum in the tensor power is unnormalised. Pairing it with a pure
tensor gives a determinant. Alternating the other input contributes a factor
of `r!`, so the isometric convention scales the sum by `1 / √(r!)`.
-/
noncomputable section
namespace Positive.Active.Deng

variable {r : ℕ} {κ : Type*} [Fintype κ]

/-- The signed sum, without division by the number of permutations. -/
def hilbertAlt (v : Fin r → EuclideanSpace ℂ κ) : EuclideanSpace ℂ (Fin r → κ) :=
  ∑ σ : Equiv.Perm (Fin r), Equiv.Perm.sign σ •
    hilbertPure (η := fun _ : Fin r => κ) (v ∘ σ)

/-- Alternating just the first input gives the Leibniz formula. The signs
are integers and hence fixed by conjugation in the first input. -/
theorem inner_hilbertAlt_hilbertPure (v w : Fin r → EuclideanSpace ℂ κ) :
    inner ℂ (hilbertAlt v) (hilbertPure (η := fun _ : Fin r => κ) w) =
      (Matrix.of fun i j => inner ℂ (v i) (w j)).det := by
  simp only [hilbertAlt, sum_inner, Units.smul_def, inner_smul_left_eq_smul,
    inner_hilbertPure, Function.comp_apply, Matrix.det_apply, Matrix.of_apply]

/-- The exact mixed Hermitian pairing. Each permutation of the second input
permutes the columns of the determinant, cancelling its own sign. -/
theorem inner_hilbertAlt (v w : Fin r → EuclideanSpace ℂ κ) :
    inner ℂ (hilbertAlt v) (hilbertAlt w) =
      (r.factorial : ℂ) * (Matrix.of fun i j => inner ℂ (v i) (w j)).det := by
  let G := Matrix.of fun i j => inner ℂ (v i) (w j)
  conv_lhs => rhs; unfold hilbertAlt
  rw [inner_sum]
  calc
    _ = ∑ _σ : Equiv.Perm (Fin r), G.det := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Units.smul_def, inner_smul_right_eq_smul, inner_hilbertAlt_hilbertPure,
        zsmul_eq_mul]
      change ((Equiv.Perm.sign σ : ℤ) : ℂ) * (G.submatrix id σ).det = G.det
      rw [Matrix.det_permute', ← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self,
        Int.cast_one, one_mul]
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- Squared product norm of one alternating tensor, including rank zero. -/
theorem norm_sq_hilbertAlt (v : Fin r → EuclideanSpace ℂ κ) :
    ‖hilbertAlt v‖ ^ 2 = (r.factorial : ℝ) * (Matrix.gram ℂ v).det.re := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_hilbertAlt, RCLike.re_to_complex,
    ← Complex.ofReal_natCast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Matrix.gram]

/-- The normalisation for the determinant metric, not the averaging projector. -/
def normalizedHilbertAlt (v : Fin r → EuclideanSpace ℂ κ) : EuclideanSpace ℂ (Fin r → κ) :=
  (Real.sqrt (r.factorial : ℝ))⁻¹ • hilbertAlt v

/-- With the isometric normalisation the mixed pairing is exactly the determinant. -/
theorem inner_normalizedHilbertAlt (v w : Fin r → EuclideanSpace ℂ κ) :
    inner ℂ (normalizedHilbertAlt v) (normalizedHilbertAlt w) =
      (Matrix.of fun i j => inner ℂ (v i) (w j)).det := by
  have h : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos r).ne'
  rw [normalizedHilbertAlt, normalizedHilbertAlt, inner_smul_left_eq_smul,
    inner_smul_right_eq_smul, ← mul_smul, ← sq, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    inner_hilbertAlt, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    inv_mul_cancel_left₀ h]

/-- Squared determinant norm in orthonormal coordinates. -/
theorem norm_sq_normalizedHilbertAlt (v : Fin r → EuclideanSpace ℂ κ) :
    ‖normalizedHilbertAlt v‖ ^ 2 = (Matrix.gram ℂ v).det.re := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_normalizedHilbertAlt, RCLike.re_to_complex, Matrix.gram]

#print axioms inner_hilbertAlt_hilbertPure
#print axioms inner_hilbertAlt
#print axioms norm_sq_hilbertAlt
#print axioms inner_normalizedHilbertAlt
#print axioms norm_sq_normalizedHilbertAlt
end Positive.Active.Deng
end
