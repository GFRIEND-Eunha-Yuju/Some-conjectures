import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import OAI.NumberTheory.Transcendence.Geo.Point.Basic
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced

/-! # Reducedness under extension of the ground field

The smooth locus is schematically dense over a perfect field. Flat base change
preserves this stronger form of density, which detects nilpotents on the pullback.
-/

open AlgebraicGeometry CategoryTheory

namespace Positive.Whole

universe u

/-- A reduced scheme locally of finite type over a perfect field is geometrically reduced. -/
theorem geometricallyReduced_of_perfectField {K : Type u} [Field K] [PerfectField K]
    {X : Scheme.{u}} (π : X ⟶ Sp K) [AlgebraicGeometry.IsReduced X] [LocallyOfFiniteType π] :
    GeometricallyReduced π := by
  have : LocallyOfFinitePresentation π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr ‹_›
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian π
  let U := π.smoothLocus
  have : IsDominant U.ι := by
    constructor
    unfold DenseRange
    rw [U.range_ι]
    exact π.dense_smoothLocus_of_perfectField
  have : IsSchemeTheoreticallyDominant U.ι := .of_isDominant _
  have hs : Smooth (U.ι ≫ π) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ ↦ x.property
  constructor
  intro L _ f X' t π' sq
  have : Flat t := MorphismProperty.of_isPullback (P := @Flat) sq.flip inferInstance
  have sqU := isPullback_morphismRestrict t U
  have : QuasiCompact (t ⁻¹ᵁ U).ι :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) sqU inferInstance
  have : IsSchemeTheoreticallyDominant (t ⁻¹ᵁ U).ι := .of_isPullback sqU
  have : Smooth ((t ⁻¹ᵁ U).ι ≫ π') :=
    MorphismProperty.of_isPullback (P := @Smooth) (sqU.paste_vert sq) hs
  have := Smooth.isReduced ((t ⁻¹ᵁ U).ι ≫ π')
  exact IsSchemeTheoreticallyDominant.isReduced (t ⁻¹ᵁ U).ι

/-- Reducedness for a specified cartesian square along any field extension in characteristic zero. -/
theorem isReduced_field_baseChange {K L : Type u} [Field K] [Field L] [CharZero K]
    {X X' : Scheme.{u}} {t : X' ⟶ X} {π' : X' ⟶ Sp L} {π : X ⟶ Sp K} {i : K →+* L}
    (sq : IsPullback t π' π (Sp.map i)) [AlgebraicGeometry.IsReduced X] [LocallyOfFiniteType π] :
    AlgebraicGeometry.IsReduced X' := by
  have := geometricallyReduced_of_perfectField π
  exact GeometricallyReduced.geometrically_isReduced (Sp.map i) t π' sq

#print axioms geometricallyReduced_of_perfectField
#print axioms isReduced_field_baseChange

end Positive.Whole
