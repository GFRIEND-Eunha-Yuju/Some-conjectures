import Mathlib
import Q476.GrowthCheckCharpoly

namespace Q476.Growth

variable {r : ℕ}

private def pairProduct (z w : ℚ × ℚ) : ℚ × ℚ :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

private def pairPower (z : ℚ × ℚ) : ℕ → ℚ × ℚ
  | 0 => (1, 0)
  | k + 1 => pairProduct (pairPower z k) z

private def rationalEvaluation (A : Matrix (Fin r) (Fin r) ℚ) (z : ℚ × ℚ) : ℚ × ℚ :=
  ∑ j : Fin (r+1), pairProduct (characteristicCoeffs A j, 0) (pairPower z j.val)

/-- Exact squared residual at a point with rational real and imaginary parts. -/
def rationalResidual (A : Matrix (Fin r) (Fin r) ℚ) (z : ℚ × ℚ) : ℚ :=
  let value := rationalEvaluation A z
  value.1 ^ 2 + value.2 ^ 2

private noncomputable def pairValue : (ℚ × ℚ) →+ ℂ where
  toFun z := ⟨(z.1 : ℝ), (z.2 : ℝ)⟩
  map_zero' := by apply Complex.ext <;> simp
  map_add' := by
    intro z w
    apply Complex.ext <;> simp

private theorem pairValue_eq (z : ℚ × ℚ) :
    pairValue z = (z.1 : ℂ) + (z.2 : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [pairValue]

private theorem pairValue_product (z w : ℚ × ℚ) :
    pairValue (pairProduct z w) = pairValue z * pairValue w := by
  apply Complex.ext <;> simp [pairValue, pairProduct]

private theorem pairValue_power (z : ℚ × ℚ) (k : ℕ) :
    pairValue (pairPower z k) = pairValue z ^ k := by
  induction k with
  | zero => simp [pairPower, pairValue_eq]
  | succ k ih => rw [pairPower, pairValue_product, ih, pow_succ]

private theorem rationalEvaluation_eq (A : Matrix (Fin r) (Fin r) ℚ) (z : ℚ × ℚ) :
    pairValue (rationalEvaluation A z) =
      (A.charpoly.map (algebraMap ℚ ℂ)).eval (pairValue z) := by
  have supportBound : A.charpoly.support ⊆ Finset.range (r+1) :=
    Polynomial.supp_subset_range (by simp [Matrix.charpoly_natDegree_eq_dim])
  rw [rationalEvaluation, map_sum, Polynomial.eval_map, Polynomial.eval₂_eq_sum,
    Polynomial.sum_eq_of_subset
      (fun j a => algebraMap ℚ ℂ a * pairValue z ^ j) (fun j => by simp) supportBound,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [pairValue_product, pairValue_power, characteristicCoeffs_eq]
  have rational (a : ℚ) : pairValue (a, 0) = algebraMap ℚ ℂ a := by
    rw [pairValue_eq]
    simp
  rw [rational]

theorem rationalResidual_eq (A : Matrix (Fin r) (Fin r) ℚ) (z : ℚ × ℚ) :
    (rationalResidual A z : ℝ) =
      ‖(A.charpoly.map (algebraMap ℚ ℂ)).eval ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)‖ ^ 2 := by
  rw [← pairValue_eq z, ← rationalEvaluation_eq, Complex.sq_norm, Complex.normSq_apply]
  simp only [rationalResidual, Rat.cast_add, sq]
  rfl

end Q476.Growth
