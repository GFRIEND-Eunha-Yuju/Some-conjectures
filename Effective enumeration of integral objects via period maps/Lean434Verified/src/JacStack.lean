import Mathlib

namespace Bridge434.Jac

noncomputable section

variable {K r n : Type*} [Field K]

def stack (G : Matrix r (r ⊕ n) K) (D : Matrix n (r ⊕ n) K) :
    Matrix (r ⊕ n) (r ⊕ n) K :=
  Matrix.of fun i j => Sum.elim (fun a => G a j) (fun b => D b j) i

variable [Fintype r] [Fintype n]

theorem stack_mul (G : Matrix r (r ⊕ n) K) (D : Matrix n (r ⊕ n) K)
    (C : Matrix (r ⊕ n) (r ⊕ n) K) :
    stack G D * C = stack (G * C) (D * C) := by
  ext i j
  cases i <;> rfl

variable [DecidableEq r] [DecidableEq n]

theorem det_stack_zero (G : Matrix r (r ⊕ n) K) (D : Matrix n (r ⊕ n) K)
    (h : ∀ i j, G i (.inr j) = 0) :
    (stack G D).det =
      (G.submatrix id Sum.inl).det * (D.submatrix id Sum.inr).det := by
  have block : stack G D = Matrix.fromBlocks (G.submatrix id Sum.inl)
      (0 : Matrix r n K) (D.submatrix id Sum.inl) (D.submatrix id Sum.inr) := by
    ext i j
    cases i <;> cases j
    · rfl
    · exact h _ _
    · rfl
    · rfl
  rw [block, Matrix.det_fromBlocks_zero₁₂]

end

end Bridge434.Jac
