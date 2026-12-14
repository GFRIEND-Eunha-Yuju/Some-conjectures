import Q473.HeightBridge.QuotientSections

/-!
# The grading on a quotient by a homogeneous ideal

If representatives of different degree pieces coincide modulo the ideal,
projecting their difference to a single degree proves that its component
already belongs to the ideal. This gives independence of the image pieces.
-/

namespace Q473.Height

open MvPolynomial DirectSum

attribute [local instance] MvPolynomial.gradedAlgebra

variable {D k : Type} [Field k] (I : Ideal (MvPolynomial D k))

/-- Products of the image pieces have the expected degree. -/
theorem quotientPieces_multiplicative : SetLike.GradedMonoid (quotientPieces I) where
  one_mem := by
    simpa using quotientPieces_mem I (MvPolynomial.isHomogeneous_one D k)
  mul_mem i j a b ha hb := by
    obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp ha
    obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hb
    exact Submodule.mem_map.mpr ⟨f * g, MvPolynomial.IsHomogeneous.mul hf hg,
      map_mul (Ideal.Quotient.mkₐ k I) f g⟩

/-- Every element is the sum of its finitely many homogeneous components. -/
theorem quotientPieces_span : ⨆ n, quotientPieces I n = ⊤ := by
  change (⨆ n, (homogeneousSubmodule D k n).map (Ideal.Quotient.mkₐ k I).toLinearMap) = ⊤
  rw [← Submodule.map_iSup,
    (Decomposition.isInternal (homogeneousSubmodule D k)).submodule_iSup_eq_top]
  apply top_unique
  intro y _
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective k I y
  exact Submodule.mem_map.mpr ⟨f, trivial, rfl⟩

/-- Homogeneity is used only when passing from an equality modulo the
ideal to the corresponding equality in degree i. -/
theorem quotientPieces_independent (hI : I.IsHomogeneous (homogeneousSubmodule D k)) :
    iSupIndep (quotientPieces I) := by
  intro i
  rw [Submodule.disjoint_def]
  intro y hy hy'
  obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hy
  unfold quotientPieces at hy'
  simp only [← Submodule.map_iSup] at hy'
  obtain ⟨g, hg, he⟩ := Submodule.mem_map.mp hy'
  have hker : f - g ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, sub_eq_zero]
    exact he.symm
  have hle : (⨆ j, ⨆ (_ : j ≠ i), homogeneousSubmodule D k j) ≤
      LinearMap.ker (GradedAlgebra.proj (homogeneousSubmodule D k) i) := by
    refine iSup_le fun j => iSup_le fun hji => ?_
    intro p hp
    exact decompose_of_mem_ne (homogeneousSubmodule D k) hp hji
  have hzero : GradedAlgebra.proj (homogeneousSubmodule D k) i g = 0 := hle hg
  have hsame : GradedAlgebra.proj (homogeneousSubmodule D k) i f = f :=
    decompose_of_mem_same (homogeneousSubmodule D k) hf
  have hproj : GradedAlgebra.proj (homogeneousSubmodule D k) i (f - g) ∈ I :=
    hI i hker
  rw [map_sub, hsame, hzero, sub_zero] at hproj
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hproj

/-- Equip the explicit image pieces with the quotient grading. -/
noncomputable def quotientPiecesGrading (hI : I.IsHomogeneous (homogeneousSubmodule D k)) :
    GradedRing (quotientPieces I) := by
  let _ := quotientPieces_multiplicative I
  exact (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (quotientPieces_independent I hI) (quotientPieces_span I)).gradedAlgebra

end Q473.Height
