import Mathlib.RingTheory.PowerBasis
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace Q478.Arith

noncomputable section

def companionMatrix (n : ℕ) (p : Polynomial ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j : Fin n =>
    if j.val + 1 = n then -p.coeff i.val else if i.val = j.val + 1 then 1 else 0

theorem leftMulMatrix_eq_companion {K : Type*} [Field K] [Algebra ℚ K]
    (P : PowerBasis ℚ K) :
    Algebra.leftMulMatrix P.basis P.gen = companionMatrix P.dim (minpoly ℚ P.gen) := by
  simpa only [P.minpolyGen_eq, companionMatrix] using P.leftMulMatrix

def companionTraceMatrix (n : ℕ) (p : Polynomial ℚ) (D : ℚ) :
    Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j : Fin n =>
    Matrix.trace ((D • companionMatrix n p) ^ (i.val + j.val))

def companionTraceDet (p : Polynomial ℚ) (D : ℚ) : ℚ :=
  (companionTraceMatrix p.natDegree p D).det

def companionTraceBound (p : Polynomial ℚ) (D : ℚ) : ℕ :=
  (companionTraceDet p D).num.natAbs

theorem companionTraceDet_minpoly {K : Type*} [Field K] [Algebra ℚ K]
    (P : PowerBasis ℚ K) (D : ℚ) :
    companionTraceDet (minpoly ℚ P.gen) D =
      (companionTraceMatrix P.dim (minpoly ℚ P.gen) D).det := by
  unfold companionTraceDet
  rw [P.natDegree_minpoly]

end

end Q478.Arith
