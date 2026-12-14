import Q472.Univariate.Integral
import Q472.Spectrum.Field
import Q472.Spectrum.Polynomial
import Q472.Linear.Chain

/-! The rational binomial expansion of an integer orbit on a unipotent chain. -/

namespace Q472.Univariate.Chain

open Q472.Spectrum.FieldData

variable {r : ℕ}

def vectors (A : Matrix (Fin r) (Fin r) ℤ) (y : Fin r → ℤ)
    (D : ℕ) (i : Fin (D + 1)) : Fin r → ℚ :=
  Integral.vectorQ (((A - 1) ^ i.val).mulVec y)

private theorem pow_vectorQ (A : Matrix (Fin r) (Fin r) ℤ) (n : ℕ) (y : Fin r → ℤ) :
    (operator (K := ℚ) A ^ n) (Integral.vectorQ y) =
      Integral.vectorQ ((A ^ n).mulVec y) :=
  operator_pow_apply (K := ℚ) A n y

private theorem vectorQ_zero : Integral.vectorQ (0 : Fin r → ℤ) = 0 := by
  funext i
  simp [Integral.vectorQ]

private theorem operator_split (A : Matrix (Fin r) (Fin r) ℤ) :
    operator (K := ℚ) A = (1 : ℚ) • (1 : Module.End ℚ (Fin r → ℚ)) +
      operator (K := ℚ) (A - 1) := by
  let F : Matrix (Fin r) (Fin r) ℤ →+* Matrix (Fin r) (Fin r) ℚ :=
    (Int.castRingHom ℚ).mapMatrix
  have hone : (1 : Matrix (Fin r) (Fin r) ℚ).toLin' =
      (1 : Module.End ℚ (Fin r → ℚ)) := Matrix.toLin'_one
  rw [one_smul]
  change (F A).toLin' = (1 : Module.End ℚ (Fin r → ℚ)) + (F (A - 1)).toLin'
  rw [map_sub F, map_one, map_sub, hone, add_comm, sub_add_cancel]

/-- If the chain has exact length D+1, its coefficient vectors are independent. -/
theorem linearIndependent_vectors (A : Matrix (Fin r) (Fin r) ℤ) (y : Fin r → ℤ)
    (D : ℕ) (hne : ((A - 1) ^ D).mulVec y ≠ 0)
    (hz : ((A - 1) ^ (D + 1)).mulVec y = 0) :
    LinearIndependent ℚ (vectors A y D) := by
  have hlast : (operator (K := ℚ) (A - 1) ^ D) (Integral.vectorQ y) ≠ 0 := by
    rw [pow_vectorQ]
    intro h
    exact hne (Integral.vectorQ_injective (h.trans vectorQ_zero.symm))
  have hnext : (operator (K := ℚ) (A - 1) ^ (D + 1)) (Integral.vectorQ y) = 0 := by
    rw [pow_vectorQ, hz, vectorQ_zero]
  have hv : vectors A y D = fun i : Fin (D + 1) =>
      (operator (K := ℚ) (A - 1) ^ i.val) (Integral.vectorQ y) := by
    funext i
    exact (pow_vectorQ (A - 1) i.val y).symm
  rw [hv]
  exact Q472.Linear.Chain.linearIndependent_pow_apply
    (operator (K := ℚ) (A - 1)) (Integral.vectorQ y) D hlast hnext

/-- The expansion also holds with trailing zero coefficients. -/
theorem pow_mulVec_eq_sum (A : Matrix (Fin r) (Fin r) ℤ) (y : Fin r → ℤ)
    (D : ℕ) (hz : ((A - 1) ^ (D + 1)).mulVec y = 0) (n : ℕ) :
    Integral.vectorQ ((A ^ n).mulVec y) =
      ∑ i : Fin (D + 1), (n.choose i.val : ℚ) • vectors A y D i := by
  have hnext : (operator (K := ℚ) (A - 1) ^ (D + 1)) (Integral.vectorQ y) = 0 := by
    rw [pow_vectorQ, hz, vectorQ_zero]
  simpa only [pow_vectorQ, one_pow, mul_one, vectors] using
    Q472.Spectrum.PolynomialOrbit.pow_apply_eq_sum
      (operator (K := ℚ) A) (operator (K := ℚ) (A - 1)) 1
      (Integral.vectorQ y) D n (operator_split A) hnext

end Q472.Univariate.Chain
