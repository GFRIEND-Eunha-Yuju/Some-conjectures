import Mathlib

open Cardinal

/-- A finite type integral coefficient algebra lies in a countable algebraically
closed subfield of the complex numbers. -/
theorem positiveSmoothRET_countable_field (R : Subalgebra ℤ ℂ) [Algebra.FiniteType ℤ R] :
    ∃ (K : IntermediateField ℚ ℂ), Countable K ∧ IsAlgClosed K ∧ ∀ x ∈ R, x ∈ K := by
  obtain ⟨s, hs⟩ := R.fg_iff_finiteType.mpr inferInstance
  let F := IntermediateField.adjoin ℚ (s : Set ℂ)
  have hF : #F ≤ ℵ₀ := by
    refine (IntermediateField.cardinalMk_adjoin_le ℚ (s : Set ℂ)).trans ?_
    exact sup_le (sup_le mk_le_aleph0
      (le_aleph0_iff_set_countable.mpr s.finite_toSet.countable)) le_rfl
  have hR : R ≤ F.toSubalgebra.restrictScalars ℤ := by
    rw [← hs]
    exact Algebra.adjoin_le (IntermediateField.subset_adjoin ℚ (s : Set ℂ))
  refine ⟨(algebraicClosure F ℂ).restrictScalars ℚ, ?_, ?_, ?_⟩
  · change Countable (algebraicClosure F ℂ)
    exact mk_le_aleph0_iff.mp ((Algebra.IsAlgebraic.cardinalMk_le_max F
      (algebraicClosure F ℂ)).trans (max_le hF le_rfl))
  · change IsAlgClosed (algebraicClosure F ℂ)
    exact IsAlgClosure.isAlgClosed F
  · intro x hx
    exact (algebraicClosure F ℂ).algebraMap_mem (⟨x, hR hx⟩ : F)
