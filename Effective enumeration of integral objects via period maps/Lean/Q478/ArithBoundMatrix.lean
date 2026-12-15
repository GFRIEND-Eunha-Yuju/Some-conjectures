import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.PowerBasis

namespace Q478.Arith

variable {K : Type*} [Field K] [CharZero K]

/-- Trace pairing of powers of the scaled generator, computed in the original
power basis. This identity also applies to a singular family. -/
theorem discr_scaled_eq_trace_det (P : PowerBasis ℚ K) (D : ℚ) :
    Algebra.discr ℚ (fun i : Fin P.dim => (D • P.gen) ^ i.val) =
      Matrix.det (Matrix.of fun i j : Fin P.dim =>
        Matrix.trace ((D • Algebra.leftMulMatrix P.basis P.gen) ^ (i.val + j.val))) := by
  unfold Algebra.discr
  apply congrArg Matrix.det
  ext i j
  rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, ← pow_add,
    Algebra.trace_eq_matrix_trace P.basis, map_pow, map_smul, Matrix.of_apply]

/-- The matrix on the right uses only the coefficients of the input polynomial. -/
theorem discr_scaled_eq_coeff_det (P : PowerBasis ℚ K) (D : ℚ) :
    Algebra.discr ℚ (fun i : Fin P.dim => (D • P.gen) ^ i.val) =
      Matrix.det (Matrix.of fun i j : Fin P.dim =>
        Matrix.trace ((D • (Matrix.of fun a b : Fin P.dim =>
          if b.val + 1 = P.dim then -(minpoly ℚ P.gen).coeff a.val
          else if a.val = b.val + 1 then (1 : ℚ) else 0)) ^ (i.val + j.val))) := by
  simp only [discr_scaled_eq_trace_det, P.leftMulMatrix, P.minpolyGen_eq]

end Q478.Arith
