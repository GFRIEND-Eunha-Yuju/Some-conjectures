import Q472.Arithmetic.MatrixSearch

/-!
An integer annihilator found for a rational matrix also annihilates each
of its complex eigenvalues. The induction works for every coefficient list
and only uses the row equations for the given eigenvector.
-/

namespace Q472.Arithmetic.MatrixEigen

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem horner_action (M : Matrix ι ι ℚ) (v : ι → ℂ) (z : ℂ)
    (he : ∀ i, (∑ j, (M i j : ℂ) * v j) = z * v i)
    (l : List ℤ) (i : ι) :
    (∑ j, Rat.castHom ℂ (MatrixSearch.horner M l i j) * v j) =
      Enumerate.horner z l * v i := by
  induction l generalizing i with
  | nil => simp [MatrixSearch.horner, Enumerate.horner]
  | cons c l ih =>
    simp only [MatrixSearch.horner, Enumerate.horner, Matrix.add_apply,
      map_add, add_mul, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp only [Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      calc
        _ = ∑ k, (M i k : ℂ) * (Enumerate.horner z l * v k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.mul_sum, ih k] <;> rfl
        _ = Enumerate.horner z l * (∑ k, (M i k : ℂ) * v k) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
        _ = _ := by rw [he i, mul_left_comm]
    · rw [Finset.sum_eq_single i]
      · rw [← Matrix.diagonal_intCast, Matrix.diagonal_apply_eq, map_intCast]
      · intro j _ hji
        rw [← Matrix.diagonal_intCast, Matrix.diagonal_apply_ne _ hji.symm, map_zero, zero_mul]
      · simp

theorem annihilate [Nonempty ι] (M : Matrix ι ι ℚ) (v : ι → ℂ) (z : ℂ)
    (hv : v ≠ 0) (he : ∀ i, (∑ j, (M i j : ℂ) * v j) = z * v i) :
    Enumerate.horner z (MatrixSearch.find M) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have h := horner_action M v z he (MatrixSearch.find M) i
  rw [MatrixSearch.find_zero] at h
  have hz : Enumerate.horner z (MatrixSearch.find M) * v i = 0 := by
    simpa using h.symm
  exact (mul_eq_zero.mp hz).resolve_right hi

end Q472.Arithmetic.MatrixEigen
