import Q475.WronskianCriterion
import Q475.WronskianRatio

namespace Q475

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {n : ℕ}

/-- Remove the multiplicative factor in each column. -/
noncomputable def normalizedDerivatives (D : Derivation K F F) (x y : Fin (n+1) → F) :
    Matrix (Fin n) (Fin (n+1)) F :=
  Matrix.of fun i j => D^[i.val] (x j) / y j

/-- Along a constant-field circuit, each quotient of multiplicative factors
is a constant times a quotient of two nonzero normalized minors. -/
theorem wronskian_circuit_ratio (D : Derivation K F F)
    (hconst : ∀ z : F, D z = 0 → ∃ b : K, algebraMap K F b = z)
    (x y : Fin (n+1) → F) (c : Fin (n+1) → K)
    (hy : ∀ j, y j ≠ 0) (hc : ∀ j, c j ≠ 0)
    (he : ∑ j, c j • x j = 0)
    (hli : LinearIndependent K (fun j : Fin n => x j.succ)) (j : Fin n) :
    ∃ σ : Fin n → Fin (n+1), ((normalizedDerivatives D x y).submatrix id σ).det ≠ 0 ∧
      ((normalizedDerivatives D x y).submatrix id Fin.succ).det ≠ 0 ∧
      y j.succ / y 0 = -(algebraMap K F (c 0) / algebraMap K F (c j.succ)) *
        (((normalizedDerivatives D x y).submatrix id σ).det /
          ((normalizedDerivatives D x y).submatrix id Fin.succ).det) := by
  let B := normalizedDerivatives D x y
  have hker : ∀ i, ∑ k, B i k * y k * algebraMap K F (c k) = 0 := by
    intro i
    simp only [B, normalizedDerivatives, Matrix.of_apply, div_mul_cancel₀ _ (hy _)]
    exact iterate_constant_relation D x c he i.val
  have hdet : (B.submatrix id Fin.succ).det ≠ 0 := by
    have hmatrix : wronskianMatrix D (fun k : Fin n => x k.succ) =
        Matrix.of (fun i k => y k.succ * (B.submatrix id Fin.succ) i k) := by
      ext i k
      change D^[i.val] (x k.succ) = y k.succ * (D^[i.val] (x k.succ) / y k.succ)
      rw [mul_comm, div_mul_cancel₀ _ (hy _)]
    have h := wronskian_det_ne_zero D hconst _ hli
    rw [hmatrix, Matrix.det_mul_row] at h
    exact right_ne_zero_of_mul h
  obtain ⟨σ, hσ, hratio⟩ := wronskian_ratio B y c hy hc hker hdet j
  exact ⟨σ, hσ, hdet, hratio⟩

end Q475
