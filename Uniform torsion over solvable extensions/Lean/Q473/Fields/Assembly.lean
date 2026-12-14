import Q473.Fields.Basic
import Q473.Fields.Finite
import Q473.Fields.Union

/-! Rational coordinates over the solvable tower are fixed by one derived group. -/

namespace Q473.Fields

variable (K : Type*) [Field K]

theorem derivedSeries_le_layer_fixingSubgroup (h : ℕ) :
    Subgroup.derivedSeries (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) h ≤
      (solvableLayer K h).fixingSubgroup := by
  apply (IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).mp
  unfold solvableLayer
  refine iSup_le fun E => iSup_le fun _ => iSup_le fun hg => iSup_le fun he => ?_
  let _ : IsGalois K E := hg
  exact (IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).mpr
    (derivedSeries_le_fixingSubgroup E he)

theorem derived_fixes_layer (h : ℕ) (x : AlgebraicClosure K)
    (hx : x ∈ solvableLayer K h) :
    ∀ σ ∈ Subgroup.derivedSeries (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) h,
      σ x = x := by
  intro σ hσ
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp
    (derivedSeries_le_layer_fixingSubgroup K h hσ) x hx

theorem mem_solvableClosure_iff (x : AlgebraicClosure K) :
    x ∈ solvableClosure K ↔ ∃ h, x ∈ solvableLayer K h :=
  mem_iSup_iff_exists_level (solvableLayer_mono K) x

theorem tuple_mem_solvableClosure_iff {ι : Type*} [Finite ι] (x : ι → AlgebraicClosure K) :
    (∀ i, x i ∈ solvableClosure K) ↔ ∃ h, ∀ i, x i ∈ solvableLayer K h :=
  tuple_mem_iSup_iff_exists_level (solvableLayer_mono K) x

theorem tuple_derived_fixes {ι : Type*} [Finite ι] (x : ι → AlgebraicClosure K)
    (hx : ∀ i, x i ∈ solvableClosure K) :
    ∃ h, ∀ σ ∈ Subgroup.derivedSeries (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) h,
      ∀ i, σ (x i) = x i := by
  obtain ⟨h, hh⟩ := (tuple_mem_solvableClosure_iff K x).mp hx
  exact ⟨h, fun σ hσ i => derived_fixes_layer K h (x i) (hh i) σ hσ⟩

/-- Equivariant coordinates can be chosen separately for each point. -/
theorem solvable_point_derived_fixes {P ι : Type*} [Finite ι]
    [MulAction (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) P]
    (x : P) (coord : P → ι → AlgebraicClosure K)
    (hsep : ∀ y, coord y = coord x → y = x)
    (heqv : ∀ (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) i,
      coord (σ • x) i = σ (coord x i)) (hx : ∀ i, coord x i ∈ solvableClosure K) :
    ∃ h, ∀ σ ∈ Subgroup.derivedSeries (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) h,
      σ • x = x := by
  obtain ⟨h, hh⟩ := tuple_derived_fixes K (coord x) hx
  exact ⟨h, fun σ hσ => hsep _ (funext fun i => (heqv σ i).trans (hh σ hσ i))⟩

end Q473.Fields
