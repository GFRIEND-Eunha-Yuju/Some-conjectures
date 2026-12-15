import Mathlib

namespace Bridge434.Jac

variable {σ n K : Type*} [DecidableEq σ] [CommRing K]

/-- Coefficients of the twisted differential on a projective chart. -/
def twistRow (x : σ → K) (a b : σ) : σ → K :=
  x a • (Pi.single b 1 : σ → K) - x b • (Pi.single a 1 : σ → K)

def twistMatrix (x : σ → K) (a : σ) (r : n → σ) : Matrix n σ K :=
  Matrix.of fun i => twistRow x a (r i)

variable [Fintype σ]

theorem twistRow_vecMul (x : σ → K) (a b : σ) (C : Matrix σ n K)
    (hx : x a = 1) (hC : C a = 0) :
    Matrix.vecMul (twistRow x a b) C = C b := by
  rw [twistRow, Matrix.sub_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul,
    Matrix.single_one_vecMul, Matrix.single_one_vecMul]
  change x a • C b - x b • C a = C b
  rw [hx, hC, one_smul, smul_zero, sub_zero]

theorem twistMatrix_mul (x : σ → K) (a : σ) (r : n → σ) (C : Matrix σ n K)
    (hx : x a = 1) (hC : C a = 0) :
    twistMatrix x a r * C = C.submatrix r id := by
  ext i j
  exact congrFun (twistRow_vecMul x a (r i) C hx hC) j

theorem det_twistMatrix_mul [Fintype n] [DecidableEq n]
    (x : σ → K) (a : σ) (r : n → σ) (C : Matrix σ n K)
    (hx : x a = 1) (hC : C a = 0) :
    (twistMatrix x a r * C).det = (C.submatrix r id).det := by
  rw [twistMatrix_mul x a r C hx hC]

end Bridge434.Jac
