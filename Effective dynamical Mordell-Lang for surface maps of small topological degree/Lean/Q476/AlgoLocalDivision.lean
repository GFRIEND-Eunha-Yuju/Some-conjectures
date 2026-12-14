import Q476.AlgoLocalCharts

namespace Q476.Algo.LocalCharts

variable {R : Type*} [CommRing R] {d : ℕ}

/-- One target coordinate is a local generator precisely when all the
corresponding affine ratios have a common denominator outside the prime. -/
theorem regularAt_iff_local_division (F : Fin d → R) (p : Ideal R) [p.IsPrime] :
    RegularAt F p ↔ ∃ j, ∀ i,
      algebraMap R (Localization.AtPrime p) (F j) ∣
        algebraMap R (Localization.AtPrime p) (F i) := by
  have divide (j i : Fin d) :
      algebraMap R (Localization.AtPrime p) (F j) ∣
        algebraMap R (Localization.AtPrime p) (F i) ↔
      ∃ u : R, u ∉ p ∧ u * F i ∈ Ideal.span {F j} := by
    have eq := IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl
      (Localization.AtPrime p) (Ideal.span {F j}) (F i)
    rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at eq
    exact eq
  constructor
  · rintro ⟨j, u, hu, h⟩
    exact ⟨j, fun i => (divide j i).mpr ⟨u, hu, h i⟩⟩
  · rintro ⟨j, h⟩
    choose u hu hm using fun i => (divide j i).mp (h i)
    let v : Fin d → p.primeCompl := fun i => ⟨u i, hu i⟩
    refine ⟨j, (∏ i, v i).val, (∏ i, v i).property, ?_⟩
    intro i
    rw [← Finset.prod_erase_mul Finset.univ v (Finset.mem_univ i)]
    change (∏ k ∈ Finset.univ.erase i, v k).val * u i * F i ∈ Ideal.span {F j}
    rw [mul_assoc]
    exact Ideal.mul_mem_left _ _ (hm i)

end Q476.Algo.LocalCharts
