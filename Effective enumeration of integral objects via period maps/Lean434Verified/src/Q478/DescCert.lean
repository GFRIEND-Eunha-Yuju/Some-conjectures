import Q478.DescCertInverse
import Q478.DescCertPoint
import Q478.DescCertUnit
import Q478.DescCertFinite
import Mathlib.Data.Fintype.Sum

namespace Q478.Desc

open MvPolynomial

variable {K σ ι τ : Type} [Field K] [Finite σ] [Fintype ι] [Fintype τ]
    (Ω : Type*) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]

theorem solution_excludes_unit (f : ι → MvPolynomial σ K)
    (x : σ → Ω) (hx : ∀ i, aeval x (f i) = 0) :
    (1 : MvPolynomial σ K) ∉ Ideal.span (Set.range f) := by
  intro h
  obtain ⟨u, hu⟩ := (unit_certificate_iff f).mp h
  have e := congrArg (aeval x) hu
  simp only [map_sum, map_mul, hx, mul_zero, Finset.sum_const_zero, map_one] at e
  exact zero_ne_one e

theorem no_solution_iff_unit (f : ι → MvPolynomial σ K) :
    (¬ ∃ x : σ → Ω, ∀ i, aeval x (f i) = 0) ↔
      ∃ u : ι → MvPolynomial σ K, ∑ i, u i * f i = 1 := by
  rw [← unit_certificate_iff]
  constructor
  · intro h
    by_contra hn
    obtain ⟨A, hA, ha, hd, hs⟩ := exists_finite_field_solution f hn
    exact h (finiteAlgebra_solution K A Ω f hs)
  · rintro hu ⟨x, hx⟩
    exact solution_excludes_unit Ω f x hx hu

/-- A witness algebra may contain nilpotents. Only the augmented system
with inverse variables is tested in the algebra. -/
theorem solution_iff_finite_algebra (f : ι → MvPolynomial σ K) :
    (∃ x : σ → Ω, ∀ i, aeval x (f i) = 0) ↔
      ∃ (A : Type) (_ : CommRing A) (_ : Nontrivial A) (_ : Algebra K A)
        (_ : FiniteDimensional K A), ∃ x : σ → A, ∀ i, aeval x (f i) = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨A, hA, ha, hd, hs⟩ :=
      exists_finite_field_solution f (solution_excludes_unit Ω f x hx)
    exact ⟨A, inferInstance, inferInstance, ha, hd, hs⟩
  · rintro ⟨A, hA, hn, ha, hd, hs⟩
    exact finiteAlgebra_solution K A Ω f hs

theorem mixed_certificates (f : ι → MvPolynomial σ K) (g : τ → MvPolynomial σ K) :
    ((∃ x : σ → Ω, (∀ i, aeval x (f i) = 0) ∧ ∀ j, aeval x (g j) ≠ 0) ↔
      ∃ (A : Type) (_ : CommRing A) (_ : Nontrivial A) (_ : Algebra K A)
        (_ : FiniteDimensional K A), ∃ y : σ ⊕ τ → A,
          ∀ i, aeval y (inverseSystem f g i) = 0) ∧
    ((¬ ∃ x : σ → Ω, (∀ i, aeval x (f i) = 0) ∧ ∀ j, aeval x (g j) ≠ 0) ↔
      ∃ u : ι ⊕ τ → MvPolynomial (σ ⊕ τ) K, ∑ i, u i * inverseSystem f g i = 1) := by
  rw [← exists_inverseSystem_iff (Ω := Ω) f g]
  exact ⟨solution_iff_finite_algebra Ω _, no_solution_iff_unit Ω _⟩

end Q478.Desc
