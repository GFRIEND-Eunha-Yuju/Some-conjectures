import Mathlib

namespace Q475

/-- A polynomial relation would already be a linear relation between
characters with nonnegative exponents. -/
theorem algebraicIndependent_of_character_linear {n : ℕ} {F : Type*}
    [Field F] [Algebra ℂ F] (y : Fin n → F)
    (hlin : ∀ (S : Finset (Fin n → ℤ)) (p : (Fin n → ℤ) → ℂ),
      (∃ u ∈ S, p u ≠ 0) →
      ∑ u ∈ S, algebraMap ℂ F (p u) * (∏ i, y i ^ (u i)) ≠ 0) :
    AlgebraicIndependent ℂ y := by
  classical
  apply algebraicIndependent_iff.mpr
  intro P he
  by_contra hP
  let e : (Fin n →₀ ℕ) → (Fin n → ℤ) := fun d i => (d i : ℤ)
  have hi : Function.Injective e := by
    intro d f h
    ext i
    exact Int.ofNat_inj.mp (congrFun h i)
  let c : (Fin n → ℤ) → ℂ := fun u => P.coeff (Function.invFun e u)
  have hc (d : Fin n →₀ ℕ) : c (e d) = P.coeff d :=
    congrArg P.coeff (Function.leftInverse_invFun hi d)
  obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr hP
  have hn : c (e d) ≠ 0 := by
    rw [hc]
    exact MvPolynomial.mem_support_iff.mp hd
  apply hlin (P.support.image e) c ⟨e d, Finset.mem_image_of_mem e hd, hn⟩
  rw [Finset.sum_image hi.injOn]
  rw [P.as_sum, map_sum] at he
  refine Eq.trans (Finset.sum_congr rfl ?_) he
  intro u _
  rw [hc, MvPolynomial.aeval_monomial, Finsupp.prod_pow]
  simp only [e, zpow_natCast]

end Q475
