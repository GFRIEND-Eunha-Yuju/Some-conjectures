import Q476.ClosureCone

/-! A homogeneous prime of transcendence degree two has infinitely many
normalized points. -/

namespace Q476.Algo

open TopologicalSpace MvPolynomial
open scoped Q476.Algo.Zariski

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type*} [Field K] {d : ℕ}

private theorem coordinates_on_one_line (J : Ideal (MvPolynomial (Fin d) K))
    (hj : J.IsHomogeneous (homogeneousSubmodule (Fin d) K))
    (h : {z : NormalPoint K d | z.val ∈ zeroLocus K J}.Subsingleton) :
    ∃ (f : MvPolynomial (Fin d) K) (c : Fin d → K),
      ∀ v ∈ zeroLocus K J, ∀ i, v i = c i * eval v f := by
  by_cases inhabited : ∃ z : NormalPoint K d, z.val ∈ zeroLocus K J
  · obtain ⟨z, hz⟩ := inhabited
    obtain ⟨j, hj', _⟩ := z.property
    refine ⟨X j, z.val, ?_⟩
    intro v hv i
    rw [eval_X]
    by_cases zero : v = 0
    · simp [zero]
    obtain ⟨w, hw, t, he⟩ := cone_normalize J hj v hv zero
    have eq : w = z := h hw hz
    rw [he, eq, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hj', mul_one, mul_comm]
  · refine ⟨0, 0, ?_⟩
    intro v hv i
    have zero : v = 0 := by
      by_contra hn
      obtain ⟨z, hz, _⟩ := cone_normalize J hj v hv hn
      exact inhabited ⟨z, hz⟩
    simp [zero]

private theorem trdeg_le_one_of_one_line [IsAlgClosed K]
    (J : Ideal (MvPolynomial (Fin d) K)) [J.IsPrime]
    (f : MvPolynomial (Fin d) K) (c : Fin d → K)
    (h : ∀ v ∈ zeroLocus K J, ∀ i, v i = c i * eval v f) :
    Algebra.trdeg K (MvPolynomial (Fin d) K ⧸ J) ≤ 1 := by
  let π := Ideal.Quotient.mkₐ K J
  let φ : Polynomial K →ₐ[K] (MvPolynomial (Fin d) K ⧸ J) := Polynomial.aeval (π f)
  let ψ : MvPolynomial (Fin d) K →ₐ[K] Polynomial K :=
    aeval fun i => Polynomial.C (c i) * Polynomial.X
  have factor : φ.comp ψ = π := by
    ext i
    have hm : X i - C (c i) * f ∈ J := by
      apply cone_mem_of_vanish J
      intro v hv
      rw [map_sub, eval_X, map_mul, eval_C, h v hv i, sub_self]
    have he : π (X i) = π (C (c i) * f) := Ideal.Quotient.eq.mpr hm
    rw [AlgHom.comp_apply]
    simp only [ψ, φ, aeval_X, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    rw [he, map_mul] <;> rfl
  have surj : Function.Surjective φ := by
    intro a
    obtain ⟨p, hp⟩ := Ideal.Quotient.mkₐ_surjective K J a
    refine ⟨ψ p, ?_⟩
    change (φ.comp ψ) p = a
    rw [factor]
    exact hp
  simpa only [Polynomial.trdeg_of_isDomain] using trdeg_le_of_surjective φ surj

theorem cone_irreducible [IsAlgClosed K] [Infinite K]
    (J : Ideal (MvPolynomial (Fin d) K)) [J.IsPrime]
    (hj : J.IsHomogeneous (homogeneousSubmodule (Fin d) K))
    (tr : Algebra.trdeg K (MvPolynomial (Fin d) K ⧸ J) = 2) :
    let C := {z : NormalPoint K d | z.val ∈ zeroLocus K J}
    IsClosed C ∧ IsPreirreducible C ∧ C.Infinite := by
  have irr := cone_preirreducible J hj
  refine ⟨cone_closed J hj, irr, ?_⟩
  intro finite
  obtain ⟨f, c, hc⟩ := coordinates_on_one_line J hj
    (finite.isDiscrete.subsingleton_of_isPreirreducible irr)
  have small := trdeg_le_one_of_one_line J f c hc
  rw [tr] at small
  exact (not_le_of_gt Cardinal.one_lt_two) small

end Q476.Algo
