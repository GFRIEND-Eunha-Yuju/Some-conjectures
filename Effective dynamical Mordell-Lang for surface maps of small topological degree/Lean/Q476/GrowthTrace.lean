import Mathlib

namespace Q476.Growth

variable {K : Type*} [Field K] [NumberField K] {r : ℕ}

/-- A scaled left inverse of the trace matrix clears the coordinates of
every integral element with respect to a rational basis of integral elements. -/
theorem trace_denominator (b : Module.Basis (Fin r) ℚ K)
    (hb : ∀ i, IsIntegral ℤ (b i)) (D : ℕ) (L : Matrix (Fin r) (Fin r) ℤ)
    (cert : ∀ i j, (∑ k, (L i k : ℚ) * Algebra.trace ℚ K (b k * b j)) =
      if i = j then (D : ℚ) else 0)
    (x : K) (hx : IsIntegral ℤ x) :
    ∀ i, ∃ z : ℤ, (D : ℚ) * b.repr x i = z := by
  have integral (k : Fin r) : ∃ t : ℤ, (t : ℚ) = Algebra.trace ℚ K (b k * x) := by
    have ht : IsIntegral ℤ (Algebra.trace ℚ K (b k * x)) :=
      Algebra.isIntegral_trace (R := ℤ) (L := ℚ) (F := K) ((hb k).mul hx)
    obtain ⟨t, heq⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral ht
    exact ⟨t, by simpa using heq⟩
  choose t ht using integral
  have expand (k : Fin r) : Algebra.trace ℚ K (b k * x) =
      ∑ j, b.repr x j * Algebra.trace ℚ K (b k * b j) := by
    calc
      _ = Algebra.trace ℚ K (b k * ∑ j, b.repr x j • b j) := by rw [b.sum_repr]
      _ = _ := by
        rw [Finset.mul_sum, map_sum]
        simp only [mul_smul_comm, map_smul, smul_eq_mul]
  intro i
  refine ⟨∑ k, L i k * t k, ?_⟩
  symm
  calc
    _ = ∑ k, (L i k : ℚ) * ∑ j, b.repr x j * Algebra.trace ℚ K (b k * b j) := by
      simp only [Int.cast_sum, Int.cast_mul, ht, expand]
    _ = ∑ j, (∑ k, (L i k : ℚ) * Algebra.trace ℚ K (b k * b j)) * b.repr x j := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    _ = (D : ℚ) * b.repr x i := by simp [cert, ite_mul]

private theorem integer_matrix_multiple (A : Matrix (Fin r) (Fin r) ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ L : Matrix (Fin r) (Fin r) ℤ,
      ∀ i j, (L i j : ℚ) = (D : ℚ) * A i j := by
  let D := ∏ ij : Fin r × Fin r, (A ij.1 ij.2).den
  have hD : 0 < D := Finset.prod_pos fun _ _ => Rat.den_pos _
  have clearEntry (i j : Fin r) : ∃ z : ℤ, (z : ℚ) = (D : ℚ) * A i j := by
    have hdvd : (A i j).den ∣ D :=
      Finset.dvd_prod_of_mem (fun ij : Fin r × Fin r => (A ij.1 ij.2).den)
        (Finset.mem_univ (i, j))
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨(k : ℤ) * (A i j).num, ?_⟩
    have hden : ((A i j).den : ℚ) ≠ 0 := by exact_mod_cast (A i j).den_ne_zero
    have hnum : ((A i j).num : ℚ) = A i j * (A i j).den :=
      (div_eq_iff hden).mp (A i j).num_div_den
    rw [Int.cast_mul, Int.cast_natCast, hnum, hk, Nat.cast_mul]
    ring
  choose L hL using clearEntry
  exact ⟨D, hD, Matrix.of L, hL⟩

/-- The trace form of a number field is nondegenerate. Clearing all entries
of its inverse gives a positive denominator and an integer certificate. -/
theorem exists_trace_denominator (b : Module.Basis (Fin r) ℚ K) :
    ∃ D : ℕ, 0 < D ∧ ∃ L : Matrix (Fin r) (Fin r) ℤ, ∀ i j,
      (∑ k, (L i k : ℚ) * Algebra.trace ℚ K (b k * b j)) =
        if i = j then (D : ℚ) else 0 := by
  have inverse : (Algebra.traceMatrix ℚ b)⁻¹ * Algebra.traceMatrix ℚ b = 1 :=
    Matrix.nonsing_inv_mul _ (Algebra.discr_isUnit_of_basis ℚ b)
  obtain ⟨D, hD, L, hL⟩ := integer_matrix_multiple (Algebra.traceMatrix ℚ b)⁻¹
  refine ⟨D, hD, L, ?_⟩
  intro i j
  calc
    _ = (D : ℚ) * ((Algebra.traceMatrix ℚ b)⁻¹ * Algebra.traceMatrix ℚ b) i j := by
      simp only [Matrix.mul_apply, Finset.mul_sum, hL, mul_assoc,
        Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    _ = _ := by rw [inverse, Matrix.one_apply]; split <;> simp

end Q476.Growth
