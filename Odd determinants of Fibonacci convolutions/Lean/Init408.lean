import Base408
open Matrix
namespace Q408
private theorem offdiag {n : Type} [Fintype n] [DecidableEq n] (U L : Matrix n n ℚ) :
    (fromBlocks 0 U L 0).det = L.det * (-U).det := by
  let A : Matrix (n ⊕ n) (n ⊕ n) ℚ := fromBlocks (1 : Matrix n n ℚ) 1 0 1
  let B : Matrix (n ⊕ n) (n ⊕ n) ℚ := fromBlocks (1 : Matrix n n ℚ) 0 (-1) 1
  have ha : A.det = 1 := by simp [A,det_fromBlocks_zero₂₁]
  have hb : B.det = 1 := by simp [B,det_fromBlocks_zero₁₂]
  have e : B * (A * (fromBlocks 0 U L 0)) = fromBlocks L U 0 (-U) := by
    simp [A,B,fromBlocks_multiply]
  simpa [det_mul,ha,hb,det_fromBlocks_zero₂₁] using congrArg Matrix.det e

theorem det0 (r : ℕ) (a : ℤ → ℚ) (h : Initial r a) : (T r a 0).det = (-1 : ℚ)^(r+1) := by
  let L : Matrix (Fin (r+1)) (Fin (r+1)) ℚ := Matrix.of fun i j => a ((r:ℤ)+1+i.val-j.val)
  let U : Matrix (Fin (r+1)) (Fin (r+1)) ℚ := Matrix.of fun i j => a ((i.val:ℤ)-((r:ℤ)+1+j.val))
  let e := (finSumFinEquiv (m := r+1) (n := r+1)).trans (finCongr (show r+1+(r+1)=2*r+1+1 by omega))
  have he : (T r a 0).submatrix e e = fromBlocks 0 U L 0 := by
    ext i j
    cases i <;> cases j <;> simp [T, e, fromBlocks, L, U] <;>
      first | apply h.1 <;> omega | congr 1 <;> omega
  rw [← det_submatrix_equiv_self e, he, offdiag,det_neg]
  have hl : L.BlockTriangular OrderDual.toDual := by
    intro i j hij
    change i < j at hij
    apply h.1 <;> omega
  have hu : U.BlockTriangular id := by
    intro i j hij
    change j < i at hij
    apply h.1 <;> omega
  have l : ∀ i, L i i = 1 := by intro i; simp [L,h.2.1]
  have u : ∀ i, U i i = (-1 : ℚ)^(r+2) := by
    intro i
    change a _ = _
    convert h.2.2 using 2
    omega
  rw [det_of_isLowerTriangular L hl,det_of_isUpperTriangular hu]
  simp only [l,u,Finset.prod_const,Finset.card_univ,Fintype.card_fin,one_pow,one_mul]
  have he : Even ((r+2)*(r+1)) := by rw [mul_comm]; exact Nat.even_mul_succ_self (r+1)
  rw [← pow_mul (-1 : ℚ) (r+2) (r+1), he.neg_one_pow, mul_one]
end Q408
