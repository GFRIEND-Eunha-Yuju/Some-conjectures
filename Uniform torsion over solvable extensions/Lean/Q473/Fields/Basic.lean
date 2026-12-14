import Mathlib

/-! Finite Galois extensions of bounded derived length inside an algebraic closure. -/

namespace Q473.Fields

variable (K : Type*) [Field K]

/-- The compositum of all finite Galois extensions of derived length at most h. -/
noncomputable def solvableLayer (h : ℕ) : IntermediateField K (AlgebraicClosure K) :=
  ⨆ (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E)
    (_ : IsGalois K E) (_ : Subgroup.derivedSeries (E ≃ₐ[K] E) h = ⊥), E

/-- The maximal solvable extension in the chosen algebraic closure. -/
noncomputable def solvableClosure : IntermediateField K (AlgebraicClosure K) :=
  ⨆ h : ℕ, solvableLayer K h

theorem le_solvableLayer (E : IntermediateField K (AlgebraicClosure K))
    [hf : FiniteDimensional K E] [hg : IsGalois K E] {h : ℕ}
    (he : Subgroup.derivedSeries (E ≃ₐ[K] E) h = ⊥) :
    E ≤ solvableLayer K h := by
  unfold solvableLayer
  exact le_iSup_of_le E (le_iSup_of_le hf (le_iSup_of_le hg (le_iSup_of_le he le_rfl)))

theorem solvableLayer_mono : Monotone (solvableLayer K) := by
  intro i j hij
  unfold solvableLayer
  refine iSup_le fun E => iSup_le fun hf => iSup_le fun hg => iSup_le fun he => ?_
  have hd : Subgroup.derivedSeries (E ≃ₐ[K] E) j = ⊥ :=
    bot_unique ((Subgroup.derivedSeries_antitone _ hij).trans he.le)
  exact le_iSup_of_le E (le_iSup_of_le hf (le_iSup_of_le hg (le_iSup_of_le hd le_rfl)))

theorem solvableLayer_le_solvableClosure (h : ℕ) :
    solvableLayer K h ≤ solvableClosure K :=
  le_iSup (solvableLayer K) h

end Q473.Fields
