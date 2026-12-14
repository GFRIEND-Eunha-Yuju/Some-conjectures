import Q474.Geometry.QuotientEuler
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Laurent equations are unchanged when the ambient field is enlarged. -/

namespace Q474.Geometry

variable {K F G κ : Type*} [Field K] [Field F] [Field G]
  [Algebra K F] [Algebra K G] [Fintype κ]

/-- Transport of K-coefficient Laurent equations along a field embedding. -/
theorem genericEquations_algHom (σ : G →ₐ[K] F) (y : κ → G) :
    genericEquations K (σ ∘ y) = genericEquations K y := by
  apply Submodule.ext
  intro p
  rw [genericEquations, genericEquations, LinearMap.mem_ker, LinearMap.mem_ker]
  have he : Finsupp.linearCombination K
      (fun u : κ → ℤ => ∏ j, (σ ∘ y) j ^ u j) p =
      σ (Finsupp.linearCombination K (fun u : κ → ℤ => ∏ j, y j ^ u j) p) := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Function.comp_apply,
      map_sum, map_smul, map_prod, map_zpow₀]
  rw [he]
  exact ⟨fun h => σ.injective (h.trans (map_zero σ).symm), fun h => by rw [h, map_zero]⟩

/-- Coordinates over the subfield they generate. -/
noncomputable def coordinatesOverAdjoin (K : Type*) [Field K] [Algebra K F]
    (y : κ → F) (j : κ) : IntermediateField.adjoin K (Set.range y) :=
  ⟨y j, IntermediateField.subset_adjoin K _ (Set.mem_range_self j)⟩

omit [Fintype κ] in
theorem coordinatesOverAdjoin_generate (K : Type*) [Field K] [Algebra K F] (y : κ → F) :
    IntermediateField.adjoin K (Set.range (coordinatesOverAdjoin K y)) = ⊤ := by
  let E := IntermediateField.adjoin K (Set.range y)
  have hmap : E ≤ (IntermediateField.adjoin K (Set.range (coordinatesOverAdjoin K y))).map
      E.val := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨coordinatesOverAdjoin K y i,
      IntermediateField.subset_adjoin K _ (Set.mem_range_self i), rfl⟩
  apply top_unique
  intro z _
  obtain ⟨u, hu, he⟩ := hmap z.property
  have heq : u = z := E.val.injective he
  exact heq ▸ hu

omit [Fintype κ] in
theorem coordinatesOverAdjoin_ne_zero (K : Type*) [Field K] [Algebra K F]
    (y : κ → F) (hy : ∀ j, y j ≠ 0) (i : κ) : coordinatesOverAdjoin K y i ≠ 0 :=
  fun h => hy i (congrArg Subtype.val h)

theorem genericEquations_adjoin (K : Type*) [Field K] [Algebra K F] (y : κ → F) :
    genericEquations K (coordinatesOverAdjoin K y) = genericEquations K y := by
  let E := IntermediateField.adjoin K (Set.range y)
  exact (genericEquations_algHom E.val (coordinatesOverAdjoin K y)).symm

variable {α : Type*} [Fintype α] {L : Submodule ℤ (α → ℤ)}

theorem anchorEquations_projected_adjoin (e : L ≃ₗ[ℤ] (κ → ℤ))
    (x : α → F) (hx : ∀ j, x j ≠ 0) (a : α → ℤ) :
    anchorEquations (genericEquations K x) e a =
      genericEquations K (coordinatesOverAdjoin K (projectedCoordinates e x hx)) := by
  rw [genericEquations_adjoin, anchorEquations_generic]

theorem projected_adjoin_no_euler [CharZero K] (x : α → F) (hx : ∀ j, x j ≠ 0)
    (e : minimalDifferenceLattice (genericEquations K x) ≃ₗ[ℤ] (κ → ℤ))
    (w : κ → ℤ)
    (h : ∀ p ∈ genericEquations K (coordinatesOverAdjoin K (projectedCoordinates e x hx)),
      diagonalOperator (fun u => ((∑ j, w j * u j : ℤ) : K)) p ∈
        genericEquations K (coordinatesOverAdjoin K (projectedCoordinates e x hx))) :
    w = 0 := by
  rw [genericEquations_adjoin] at h
  exact projected_generic_no_euler x hx e w h

end Q474.Geometry
