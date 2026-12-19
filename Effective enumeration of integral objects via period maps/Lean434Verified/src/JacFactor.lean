import JacStack
import JacTwist

namespace Bridge434.Jac

variable {K r n : Type*} [Field K] [Fintype r] [Fintype n]
  [DecidableEq r] [DecidableEq n]
  (G : Matrix r (r ⊕ n) K) (C : Matrix (r ⊕ n) (r ⊕ n) K)

/-- One scalar works for all tuples of differential rows. -/
theorem det_factor (hc : C.det ≠ 0) (h : ∀ i j, (G * C) i (.inr j) = 0) :
    ∃ c : K, ∀ D : Matrix n (r ⊕ n) K,
      (stack G D).det = c * ((D * C).submatrix id Sum.inr).det := by
  refine ⟨((G * C).submatrix id Sum.inl).det / C.det, fun D => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff hc, ← Matrix.det_mul, stack_mul,
    det_stack_zero _ _ h]

theorem det_factor_nonzero (hc : C.det ≠ 0) (h : ∀ i j, (G * C) i (.inr j) = 0)
    (hne : ∃ D : Matrix n (r ⊕ n) K, (stack G D).det ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ ∀ D : Matrix n (r ⊕ n) K,
      (stack G D).det = c * ((D * C).submatrix id Sum.inr).det := by
  obtain ⟨c, he⟩ := det_factor G C hc h
  refine ⟨c, ?_, he⟩
  obtain ⟨D, hd⟩ := hne
  intro hz
  exact hd (by rw [he, hz, zero_mul])

/-- On a normalized chart every output equals the same nonzero multiple
of the corresponding coordinate minor on tangent columns. -/
theorem chart_factor (hc : C.det ≠ 0) (h : ∀ i j, (G * C) i (.inr j) = 0)
    (x : r ⊕ n → K) (a : r ⊕ n) (hx : x a = 1)
    (ha : ∀ j, C a (.inr j) = 0)
    (hne : ∃ D : Matrix n (r ⊕ n) K, (stack G D).det ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ ∀ b : n → r ⊕ n,
      (stack G (twistMatrix x a b)).det = c * (C.submatrix b Sum.inr).det := by
  obtain ⟨c, hc', he⟩ := det_factor_nonzero G C hc h hne
  refine ⟨c, hc', fun b => ?_⟩
  rw [he]
  have hz : (C.submatrix id Sum.inr) a = 0 := funext ha
  exact congrArg (fun z => c * z) (det_twistMatrix_mul x a b (C.submatrix id Sum.inr) hx hz)

end Bridge434.Jac
