import Mathlib

namespace Q475

/-- Every subgroup of the exponent lattice admits a finite family of integral generators. -/
theorem growth_generators {n : ℕ} (L : Submodule ℤ (Fin n → ℤ)) :
    ∃ (s : ℕ) (g : Fin s → Fin n → ℤ), (∀ k, g k ∈ L) ∧
      ∀ v ∈ L, ∃ a : Fin s → ℤ, v = ∑ k, a k • g k := by
  classical
  let b := Module.finBasis ℤ L
  refine ⟨Module.finrank ℤ L, fun k => L.subtype (b k), fun k => (b k).property, ?_⟩
  intro v hv
  refine ⟨fun k => b.repr ⟨v, hv⟩ k, ?_⟩
  have h := congrArg L.subtype (b.sum_repr (⟨v, hv⟩ : L)).symm
  simp only [map_sum, map_smul] at h
  exact h

end Q475
