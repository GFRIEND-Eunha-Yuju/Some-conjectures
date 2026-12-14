import Mathlib

/-!
The integer matrix orbit used by the univariate reduction embeds
coordinatewise into the rational orbit. Equality is reflected as well.
-/

namespace Q472.Univariate.Integral

variable {r : ℕ}

def matrixQ (A : Matrix (Fin r) (Fin r) ℤ) : Matrix (Fin r) (Fin r) ℚ :=
  fun i j => (A i j : ℚ)

def vectorQ (y : Fin r → ℤ) : Fin r → ℚ := fun i => (y i : ℚ)

theorem vectorQ_injective : Function.Injective (vectorQ (r := r)) := by
  intro y z h
  funext i
  have hi : (y i : ℚ) = (z i : ℚ) := congrFun h i
  exact_mod_cast hi

theorem matrixQ_mulVec (A : Matrix (Fin r) (Fin r) ℤ) (y : Fin r → ℤ) :
    (matrixQ A).mulVec (vectorQ y) = vectorQ (A.mulVec y) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, matrixQ, vectorQ, Int.cast_sum, Int.cast_mul]

theorem pow_mulVec_succ (A : Matrix (Fin r) (Fin r) ℤ) (y : Fin r → ℤ) (n : ℕ) :
    (A ^ (n + 1)).mulVec y = A.mulVec ((A ^ n).mulVec y) := by
  rw [pow_succ', Matrix.mulVec_mulVec]

theorem vectorQ_pow_mulVec_succ (A : Matrix (Fin r) (Fin r) ℤ) (y : Fin r → ℤ)
    (n : ℕ) :
    vectorQ ((A ^ (n + 1)).mulVec y) =
      (matrixQ A).mulVec (vectorQ ((A ^ n).mulVec y)) := by
  rw [pow_mulVec_succ, matrixQ_mulVec]

theorem iterate_matrixQ (A : Matrix (Fin r) (Fin r) ℤ) (y : Fin r → ℤ) (n : ℕ) :
    ((matrixQ A).mulVec)^[n] (vectorQ y) = vectorQ ((A ^ n).mulVec y) := by
  induction n with
  | zero => simp only [Function.iterate_zero_apply, pow_zero, Matrix.one_mulVec]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, vectorQ_pow_mulVec_succ]

theorem iterate_matrixQ_apply (A : Matrix (Fin r) (Fin r) ℤ) (y : Fin r → ℤ)
    (n : ℕ) (j : Fin r) :
    ((matrixQ A).mulVec)^[n] (vectorQ y) j = (((A ^ n).mulVec y j : ℤ) : ℚ) :=
  congrFun (iterate_matrixQ A y n) j

end Q472.Univariate.Integral
