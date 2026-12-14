import Mathlib

namespace Q476.Growth

variable {K : Type*} [Field K] [NumberField K] {r : ℕ}

theorem basis_of_recovery (u : Fin r → K)
    (valid : ∃ b : Module.Basis (Fin r) ℚ K, ∀ i, u i = b i)
    (t : Fin r → K) (M : Matrix (Fin r) (Fin r) ℚ)
    (recovers : ∀ j, ∑ i, M j i • t i = u j) :
    ∃ b : Module.Basis (Fin r) ℚ K, ∀ i, t i = b i := by
  obtain ⟨b, hu⟩ := valid
  have surj : Function.Surjective (b.constr ℚ t) := by
    intro x
    refine ⟨∑ j, b.repr x j • ∑ i, M j i • b i, ?_⟩
    simp only [map_sum, map_smul, Module.Basis.constr_basis, recovers, hu]
    exact b.sum_repr x
  refine ⟨b.map (LinearEquiv.ofBijective (b.constr ℚ t)
    ⟨LinearMap.injective_iff_surjective.mpr surj, surj⟩), ?_⟩
  intro i
  change t i = b.constr ℚ t (b i)
  exact (b.constr_basis ℚ t i).symm

end Q476.Growth
