import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
Ambient linear functionals for the orbit expansions in §§3–4.
The input is independence of the coefficient vectors on one side.
The functionals act on the entire ambient space, so they can also
be evaluated on vectors from the opposite orbit. These are existence
statements. Computing such maps in coordinates uses linear elimination.
-/

namespace Q472.Linear.Duals

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] {v : ι → V}

/-- Prescribe arbitrary scalar values on an independent family. -/
theorem exists_functional (hv : LinearIndependent K v) (values : ι → K) :
    ∃ L : V →ₗ[K] K, ∀ j, L (v j) = values j := by
  have hker : LinearMap.ker (Finsupp.linearCombination K v) = ⊥ :=
    LinearMap.ker_eq_bot.mpr hv.finsuppLinearCombination_injective
  refine ⟨(Finsupp.linearCombination K values).comp
    (Finsupp.linearCombination K v).leftInverse, ?_⟩
  intro j
  have h := LinearMap.leftInverse_apply_of_inj hker (Finsupp.single j (1 : K))
  simp only [Finsupp.linearCombination_single, one_smul] at h
  rw [LinearMap.comp_apply, h, Finsupp.linearCombination_single, one_smul]

/-- One fixed functional recovers the chosen weight for every finite sum
whose index set contains the distinguished index. -/
theorem exists_reader_finset (hv : LinearIndependent K v) (i : ι) :
    ∃ L : V →ₗ[K] K, ∀ (s : Finset ι), i ∈ s → ∀ w : ι → K,
      L (∑ j ∈ s, w j • v j) = w i := by
  classical
  obtain ⟨L, hL⟩ := exists_functional hv (fun j => if j = i then 1 else 0)
  refine ⟨L, ?_⟩
  intro s hi w
  rw [map_sum, Finset.sum_eq_single_of_mem i hi]
  · simp [map_smul, hL]
  · intro j _ hji
    simp [map_smul, hL, hji]

/-- On a finite family the same functional works for all choices of weights. -/
theorem exists_reader [Fintype ι] (hv : LinearIndependent K v) (i : ι) :
    ∃ L : V →ₗ[K] K, ∀ w : ι → K, L (∑ j, w j • v j) = w i := by
  obtain ⟨L, hL⟩ := exists_reader_finset hv i
  exact ⟨L, hL Finset.univ (Finset.mem_univ i)⟩

end Q472.Linear.Duals
