import Mathlib

/-! Relative fields of definition inside a fixed algebraic closure. -/

namespace Q473.ModelBridge

/-- Passing first to an open subgroup and then to an open subgroup of it
multiplies the two relative indices. Neither subgroup needs to be normal. -/
theorem end_relative_field {K : Type} [Field K] [NumberField K] {C B : ℕ}
    (Γ : Subgroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
    (hΓ : IsOpen (Γ : Set (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)))
    (hdeg : Γ.index ≤ C) (V : Subgroup Γ) (hv : IsOpen (V : Set Γ))
    (hi : V.index ≤ B) :
    ∃ F : IntermediateField K (AlgebraicClosure K),
      FiniteDimensional K F ∧ Module.finrank K F ≤ C * B ∧
      Module.finrank ℚ F ≤ Module.finrank ℚ K * (C * B) ∧
      F.fixingSubgroup = V.map Γ.subtype := by
  have hop : IsOpen (V.map Γ.subtype : Set (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)) := by
    exact hΓ.isOpenEmbedding_subtypeVal.isOpenMap (V : Set Γ) hv
  let H : ClosedSubgroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :=
    ⟨V.map Γ.subtype, (V.map Γ.subtype).isClosed_of_isOpen hop⟩
  let F := IntermediateField.fixedField (V.map Γ.subtype)
  have hfix : F.fixingSubgroup = V.map Γ.subtype :=
    InfiniteGalois.fixingSubgroup_fixedField H
  have hfin : FiniteDimensional K F := by
    apply (InfiniteGalois.isOpen_iff_finite F).mp
    rw [hfix]
    exact hop
  have hrel : Module.finrank K F ≤ C * B := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index, hfix,
      Subgroup.index_map_subtype, Nat.mul_comm V.index Γ.index]
    exact Nat.mul_le_mul hdeg hi
  refine ⟨F, hfin, hrel, ?_, hfix⟩
  rw [← Module.finrank_mul_finrank ℚ K F]
  exact Nat.mul_le_mul_left _ hrel

end Q473.ModelBridge
