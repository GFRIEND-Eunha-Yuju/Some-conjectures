import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.MvPolynomial.Eval

namespace Q478.Desc

variable (K A Ω : Type*) [Field K] [CommRing A] [Nontrivial A]
  [Algebra K A] [FiniteDimensional K A] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]

theorem finiteAlgebra_geometricPoint : Nonempty (A →ₐ[K] Ω) := by
  obtain ⟨I, hI⟩ := Ideal.exists_maximal A
  letI : I.IsMaximal := hI
  let q : A →ₐ[K] A ⧸ I := Ideal.Quotient.mkₐ K I
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  letI : FiniteDimensional K (A ⧸ I) := Module.Finite.of_surjective q.toLinearMap hq
  exact ⟨(IsAlgClosed.lift : (A ⧸ I) →ₐ[K] Ω).comp q⟩

theorem finiteAlgebra_solution {σ ι : Type*} (f : ι → MvPolynomial σ K)
    (h : ∃ x : σ → A, ∀ i, MvPolynomial.aeval x (f i) = 0) :
    ∃ y : σ → Ω, ∀ i, MvPolynomial.aeval y (f i) = 0 := by
  obtain ⟨φ⟩ := finiteAlgebra_geometricPoint K A Ω
  obtain ⟨x, hx⟩ := h
  refine ⟨fun j => φ (x j), fun i => ?_⟩
  rw [← MvPolynomial.comp_aeval_apply x φ, hx i, map_zero]

end Q478.Desc
