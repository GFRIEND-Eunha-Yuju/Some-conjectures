import Mathlib

/-! Integral bases for the determinant formula for the norm of a coordinate ideal. -/

namespace Q476.Growth

open NumberField

/-- Index the integral basis by the degree of the number field. -/
noncomputable def integer_basis (K : Type*) [Field K] [NumberField K] :
    Module.Basis (Fin (Module.finrank ℚ K)) ℤ (𝓞 K) :=
  Module.finBasisOfFinrankEq ℤ (𝓞 K) (RingOfIntegers.rank K)

variable {K J : Type*} [Field K] [NumberField K] {y : J → 𝓞 K}

theorem coordinate_ideal_ne_bot (hy : y ≠ 0) :
    Ideal.span (Set.range y) ≠ ⊥ := by
  intro zero
  apply hy
  funext j
  have member : y j ∈ Ideal.span (Set.range y) :=
    Ideal.subset_span (Set.mem_range_self j)
  rw [zero] at member
  exact Ideal.mem_bot.mp member

/-- A basis of the coordinate ideal with the same index type as the integral basis. -/
noncomputable def coordinate_ideal_basis (hy : y ≠ 0) :
    Module.Basis (Fin (Module.finrank ℚ K)) ℤ ↥(Ideal.span (Set.range y)) :=
  Ideal.selfBasis (integer_basis K) (Ideal.span (Set.range y)) (coordinate_ideal_ne_bot hy)

end Q476.Growth
