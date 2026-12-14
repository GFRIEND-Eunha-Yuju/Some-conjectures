import Mathlib

namespace Q475

/-- Replace column `j` by the zeroth column. Keeping the other columns in place
avoids a permutation sign in the quotient of the two determinants. -/
theorem wronskian_ratio {n : ℕ} {K F : Type*} [Field K] [Field F] [Algebra K F]
    (B : Matrix (Fin n) (Fin (n+1)) F) (y : Fin (n+1) → F) (c : Fin (n+1) → K)
    (hy : ∀ j, y j ≠ 0) (hc : ∀ j, c j ≠ 0)
    (hker : ∀ i, ∑ j, B i j * y j * algebraMap K F (c j) = 0)
    (hdet : (B.submatrix id Fin.succ).det ≠ 0) (j : Fin n) :
    ∃ σ : Fin n → Fin (n+1), (B.submatrix id σ).det ≠ 0 ∧
      y j.succ / y 0 = -(algebraMap K F (c 0) / algebraMap K F (c j.succ)) *
        ((B.submatrix id σ).det / (B.submatrix id Fin.succ).det) := by
  let A := B.submatrix id Fin.succ
  let σ : Fin n → Fin (n+1) := Function.update Fin.succ j 0
  have hcol : A.updateCol j (fun i => B i 0) = B.submatrix id σ := by
    ext i k
    by_cases h : k = j
    · subst k
      simp [σ, Matrix.updateCol_self]
    · simp [A, σ, Matrix.updateCol_apply, h, Ne.symm h]
  have hsum :
      (fun i => ∑ k : Fin n, (y k.succ * algebraMap K F (c k.succ)) • A i k) =
        (-(y 0 * algebraMap K F (c 0))) • (fun i => B i 0) := by
    funext i
    have hi := hker i
    rw [Fin.sum_univ_succ] at hi
    trans ∑ k : Fin n, B i k.succ * y k.succ * algebraMap K F (c k.succ)
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp only [A, Matrix.submatrix_apply, id_eq, smul_eq_mul]
      ring
    · rw [eq_neg_of_add_eq_zero_right hi, Pi.smul_apply, smul_eq_mul]
      ring
  have hprod := Matrix.det_updateCol_sum A j
    (fun k => y k.succ * algebraMap K F (c k.succ))
  rw [hsum, Matrix.det_updateCol_smul, hcol, smul_eq_mul] at hprod
  have hcj : algebraMap K F (c j.succ) ≠ 0 := by
    intro hz
    apply hc j.succ
    apply (algebraMap K F).injective
    rw [hz, map_zero]
  refine ⟨σ, ?_, ?_⟩
  · intro hz
    rw [hz, mul_zero] at hprod
    exact mul_ne_zero (mul_ne_zero (hy j.succ) hcj) hdet hprod.symm
  · change y j.succ / y 0 = -(algebraMap K F (c 0) / algebraMap K F (c j.succ)) *
      ((B.submatrix id σ).det / A.det)
    rw [neg_mul, div_mul_div_comm, ← neg_div, div_eq_div_iff (hy 0) (mul_ne_zero hcj hdet)]
    linear_combination -hprod

end Q475
