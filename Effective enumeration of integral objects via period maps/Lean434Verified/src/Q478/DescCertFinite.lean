import Mathlib

namespace Q478.Desc

/-- Reduce the variables modulo a maximal ideal containing the equations.
Zariski's lemma makes the resulting residue field finite over the base. -/
theorem exists_finite_field_solution {K σ ι : Type} [Field K] [Finite σ]
    (f : ι → MvPolynomial σ K) (h : (1 : MvPolynomial σ K) ∉ Ideal.span (Set.range f)) :
    ∃ (A : Type) (_ : Field A) (_ : Algebra K A) (_ : FiniteDimensional K A),
      ∃ x : σ → A, ∀ i, MvPolynomial.aeval x (f i) = 0 := by
  classical
  letI := Fintype.ofFinite σ
  have hp : Ideal.span (Set.range f) ≠ ⊤ := by
    intro he
    apply h
    simp [he]
  obtain ⟨m, hm, hsub⟩ := Ideal.exists_le_maximal (Ideal.span (Set.range f)) hp
  letI : m.IsMaximal := hm
  letI := Ideal.Quotient.field m
  let q : MvPolynomial σ K →ₐ[K] (MvPolynomial σ K ⧸ m) := Ideal.Quotient.mkₐ K m
  letI : Algebra.FiniteType K (MvPolynomial σ K ⧸ m) :=
    Algebra.FiniteType.of_surjective q Ideal.Quotient.mk_surjective
  letI : FiniteDimensional K (MvPolynomial σ K ⧸ m) :=
    finite_of_finite_type_of_isJacobsonRing K (MvPolynomial σ K ⧸ m)
  refine ⟨MvPolynomial σ K ⧸ m, Ideal.Quotient.field m, inferInstance, inferInstance,
    fun j => q (MvPolynomial.X j), fun i => ?_⟩
  have heval : MvPolynomial.aeval (fun j => q (MvPolynomial.X j)) = q := by
    ext j
    simp only [MvPolynomial.aeval_X]
  rw [heval]
  change Ideal.Quotient.mk m (f i) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hsub (Ideal.subset_span (Set.mem_range_self i)))

end Q478.Desc
