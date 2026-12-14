import Mathlib

/-!
Producing the projection certificate used by Univariate.Exceptions.
A rational coordinate separates the leading coefficient from zero.
Only the finitely many denominators on the polynomial support are needed.
-/

namespace Q472.Univariate.Projection

variable {K : Type*} [Field K] [CharZero K]

/-- Some rational coordinate is nonzero at the specified element. -/
theorem exists_coordinate (x : K) (hx : x ≠ 0) : ∃ g : K →+ ℚ, g x ≠ 0 := by
  let b := Module.Free.chooseBasis ℚ K
  by_contra h
  apply hx
  apply b.repr.injective
  rw [map_zero]
  apply Finsupp.ext
  intro i
  rw [Finsupp.zero_apply]
  by_contra hi
  apply h
  refine ⟨(b.coord i).toAddMonoidHom, ?_⟩
  change b.coord i x ≠ 0
  rw [Module.Basis.coord_apply]
  exact hi

private theorem clear_denominator (r : ℚ) (m : ℕ) :
    ((r.den * m : ℕ) : ℚ) * r = ((r.num * (m : ℤ) : ℤ) : ℚ) := by
  have hden : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  rw [Nat.cast_mul, Int.cast_mul, Int.cast_natCast,
    (div_eq_iff hden).mp (Rat.num_div_den r)]
  ring

/-- Multiplying the chosen coordinate by the product of the denominators
gives integral values on all coefficients and preserves the nonzero term. -/
theorem exists_projection (p : Polynomial K) (hp : p ≠ 0) :
    ∃ (P : Polynomial ℤ) (f : K →+ ℚ),
      (∀ j, f (p.coeff j) = (P.coeff j : ℚ)) ∧ P ≠ 0 := by
  obtain ⟨g, hg⟩ := exists_coordinate p.leadingCoeff
    (Polynomial.leadingCoeff_ne_zero.mpr hp)
  let D : ℕ := ∏ i ∈ p.support, (g (p.coeff i)).den
  have hD : D ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => (g (p.coeff i)).den_ne_zero
  let f : K →+ ℚ :=
    { toFun := fun x => (D : ℚ) * g x
      map_zero' := by simp
      map_add' := fun x y => by rw [map_add, mul_add] }
  let P : Polynomial ℤ := ∑ i ∈ p.support, Polynomial.monomial i
    ((g (p.coeff i)).num * ((∏ k ∈ p.support.erase i, (g (p.coeff k)).den : ℕ) : ℤ))
  have hcoeff : ∀ j, f (p.coeff j) = (P.coeff j : ℚ) := by
    intro j
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Finset.sum_ite_eq', Finset.sum_ite_eq]
    by_cases hj : j ∈ p.support
    · rw [ite_eq_left hj]
      change (D : ℚ) * g (p.coeff j) = _
      dsimp only [D]
      rw [← Finset.mul_prod_erase p.support (fun i => (g (p.coeff i)).den) hj]
      exact clear_denominator _ _
    · have hz : p.coeff j = 0 := by simpa [Polynomial.mem_support_iff] using hj
      rw [ite_eq_right hj, hz, map_zero, Int.cast_zero]
  refine ⟨P, f, hcoeff, ?_⟩
  intro hzero
  have hlead : f p.leadingCoeff ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hD) hg
  apply hlead
  change f (p.coeff p.natDegree) = 0
  rw [hcoeff, hzero, Polynomial.coeff_zero, Int.cast_zero]

end Q472.Univariate.Projection
