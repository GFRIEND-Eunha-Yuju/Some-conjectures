import Mathlib

namespace Q476.Growth

open Matrix Polynomial

variable {r : ℕ}

/-- Evaluate the characteristic polynomial at the integers from zero through r. -/
private def characteristicValues (A : Matrix (Fin r) (Fin r) ℚ) (i : Fin (r+1)) : ℚ :=
  (Matrix.scalar (Fin r) (i.val : ℚ) - A).det

private theorem characteristicValues_eq (A : Matrix (Fin r) (Fin r) ℚ) :
    characteristicValues A =
      Matrix.vandermonde (fun i : Fin (r+1) => (i.val : ℚ)) *ᵥ
        (fun j => A.charpoly.coeff j.val) := by
  funext i
  have degreeBound : A.charpoly.natDegree < r + 1 := by
    simp [Matrix.charpoly_natDegree_eq_dim]
  have supportBound : A.charpoly.support ⊆ Finset.range (r+1) :=
    Polynomial.supp_subset_range degreeBound
  rw [characteristicValues, ← Matrix.eval_charpoly, Polynomial.eval_eq_sum,
    Polynomial.sum_eq_of_subset _ (fun j => zero_mul ((i.val : ℚ) ^ j)) supportBound,
    ← Fin.sum_univ_eq_sum_range]
  change (∑ j : Fin (r+1), A.charpoly.coeff j.val * (i.val : ℚ) ^ j.val) =
    ∑ j : Fin (r+1), (i.val : ℚ) ^ j.val * A.charpoly.coeff j.val
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

/-- Cramer's rule uses only determinants of rational matrices. -/
def characteristicCoeffs (A : Matrix (Fin r) (Fin r) ℚ) : Fin (r+1) → ℚ :=
  let V := Matrix.vandermonde (fun i : Fin (r+1) => (i.val : ℚ))
  let values := characteristicValues A
  let denominator := V.det
  fun j => V.cramer values j / denominator

theorem characteristicCoeffs_eq (A : Matrix (Fin r) (Fin r) ℚ) (j : Fin (r+1)) :
    characteristicCoeffs A j = A.charpoly.coeff j.val := by
  have nonsingular :
      (Matrix.vandermonde (fun i : Fin (r+1) => (i.val : ℚ))).det ≠ 0 := by
    apply Matrix.det_vandermonde_ne_zero_iff.mpr
    intro i k h
    exact Fin.ext (Nat.cast_injective (R := ℚ) h)
  dsimp only [characteristicCoeffs]
  rw [characteristicValues_eq, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
    Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
    div_eq_iff nonsingular]
  exact mul_comm _ _

/-- Decide integrality of all coefficients, including the constant polynomial
    arising from a matrix of size zero. -/
def integralCharacteristic (A : Matrix (Fin r) (Fin r) ℚ) : Bool :=
  let coeff := characteristicCoeffs A
  decide (∀ j : Fin (r+1), ((coeff j).num : ℚ) = coeff j)

theorem integralCharacteristic_iff (A : Matrix (Fin r) (Fin r) ℚ) :
    integralCharacteristic A = true ↔
      ∀ i : ℕ, ∃ z : ℤ, (z : ℚ) = A.charpoly.coeff i := by
  unfold integralCharacteristic
  rw [decide_eq_true_eq]
  simp only [characteristicCoeffs_eq]
  constructor
  · intro h i
    by_cases hi : i < r + 1
    · exact ⟨_, h ⟨i, hi⟩⟩
    · have above : A.charpoly.natDegree < i := by
        rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
        omega
      exact ⟨0, by rw [Polynomial.coeff_eq_zero_of_natDegree_lt above, Int.cast_zero]⟩
  · intro h j
    obtain ⟨z, hz⟩ := h j.val
    rw [← hz]
    simp

end Q476.Growth
