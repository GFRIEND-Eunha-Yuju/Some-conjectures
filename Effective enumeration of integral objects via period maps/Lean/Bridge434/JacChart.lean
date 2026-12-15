import JacOutput
import JacFactor

namespace Bridge434.Jac

open MvPolynomial

variable {K L r n : Type*} [Field K] [Field L] [Algebra K L]
    [Fintype r] [Fintype n] [DecidableEq r] [DecidableEq n]
    (g : r → MvPolynomial (r ⊕ n) K) (x : r ⊕ n → L) (a : r ⊕ n)

noncomputable def chartGrad : Matrix r (r ⊕ n) L :=
  Matrix.of fun i j => aeval x (pderiv j (g i))

theorem eval_stack (b : n → r ⊕ n) :
    aeval x (outputPoly (Equiv.refl _) g a b) =
      (stack (chartGrad g x) (twistMatrix x a b)).det := by
  rw [aeval_outputPoly]
  apply congrArg Matrix.det
  ext i j
  cases i <;> rfl

/-- A nonzero output at one tuple normalizes the entire family by a
single scalar, independent of the tuple of projective differentials. -/
theorem output_chart_factor (C : Matrix (r ⊕ n) (r ⊕ n) L)
    (hc : C.det ≠ 0) (h : ∀ i j, (chartGrad g x * C) i (.inr j) = 0)
    (hx : x a = 1) (ha : ∀ j, C a (.inr j) = 0)
    (hne : ∃ b : n → r ⊕ n, aeval x (outputPoly (Equiv.refl _) g a b) ≠ 0) :
    ∃ c : L, c ≠ 0 ∧ ∀ b : n → r ⊕ n,
      aeval x (outputPoly (Equiv.refl _) g a b) = c * (C.submatrix b Sum.inr).det := by
  obtain ⟨b, hb⟩ := hne
  rw [eval_stack] at hb
  obtain ⟨c, hne', he⟩ := chart_factor (chartGrad g x) C hc h x a hx ha
    ⟨twistMatrix x a b, hb⟩
  exact ⟨c, hne', fun d => (eval_stack g x a d).trans (he d)⟩

end Bridge434.Jac
