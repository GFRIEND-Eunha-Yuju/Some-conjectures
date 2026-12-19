import ChartFiniteType
import WholeGeometricReduced

/-! # Affineness and finite type of closed nodes in the relative atlas

The node projection factors through the base change of `D.p`. We keep the
local finite type argument independent of affineness for the reducedness step.
-/

open AlgebraicGeometry CategoryTheory Limits NumberField Bridge434.Cech ZeroJoin

namespace Positive.Whole

universe v

section Node

variable {S X Z : Scheme.{v}} {D : Atlas S} {b : X ⟶ S} {π : Z ⟶ X} {α : Z ⟶ D.U}
  (e : π ≫ b = α ≫ D.p) [IsClosedImmersion (pullback.lift π α e)]
include e

/-- The closed immersion followed by the first projection is the node projection. -/
theorem node_isAffineHom [IsAffineHom D.p] : IsAffineHom π := by
  have : IsAffineHom (pullback.fst b D.p) := MorphismProperty.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback b D.p).flip ‹IsAffineHom D.p›
  rw [← pullback.lift_fst π α e]
  infer_instance

theorem node_locallyOfFiniteType [LocallyOfFiniteType D.p] : LocallyOfFiniteType π := by
  rw [← pullback.lift_fst π α e]
  infer_instance

variable [IsAffineHom D.p] [LocallyOfFiniteType D.p]

/-- In particular this applies to `X = Sp K`. Affineness supplies quasi-compactness. -/
theorem node_affine_finiteType [IsAffine X] :
    IsAffine Z ∧ LocallyOfFiniteType π ∧ QuasiCompact π := by
  have := node_isAffineHom e
  exact ⟨isAffine_of_isAffineHom π, node_locallyOfFiniteType e, inferInstance⟩

/-- Any cartesian model over an affine base, not just the chosen pullback. -/
theorem node_affine_finiteType_baseChange {Y ZF : Scheme.{v}} [IsAffine Y]
    {u : ZF ⟶ Z} {πF : ZF ⟶ Y} {f : Y ⟶ X} (sq : IsPullback u πF π f) :
    IsAffine ZF ∧ LocallyOfFiniteType πF ∧ QuasiCompact πF := by
  have : IsAffineHom πF := MorphismProperty.of_isPullback (P := @IsAffineHom) sq
    (node_isAffineHom e)
  exact ⟨isAffine_of_isAffineHom πF,
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) sq (node_locallyOfFiniteType e),
    inferInstance⟩

end Node

/-- A reduced node in characteristic zero stays reduced along every map of field spectra. -/
theorem node_isReduced_baseChange {K F : Type v} [Field K] [Field F] [CharZero K]
    {S Z ZF : Scheme.{v}} {D : Atlas S} [LocallyOfFiniteType D.p]
    {b : Sp K ⟶ S} {π : Z ⟶ Sp K} {α : Z ⟶ D.U} (e : π ≫ b = α ≫ D.p)
    [IsClosedImmersion (pullback.lift π α e)] [AlgebraicGeometry.IsReduced Z]
    {u : ZF ⟶ Z} {πF : ZF ⟶ Sp F} {f : Sp F ⟶ Sp K} (sq : IsPullback u πF π f) :
    AlgebraicGeometry.IsReduced ZF := by
  have := node_locallyOfFiniteType e
  have := geometricallyReduced_of_perfectField π
  exact GeometricallyReduced.geometrically_isReduced f u πF sq

/-- It suffices to know the affine object scheme and finite type after composing
with a separated map to an affine scheme, e.g. the inclusion of the place open. -/
theorem node_projection_of_atlas {S Y : Scheme.{v}} (D : Atlas S) [IsAffine D.U]
    [IsAffine Y] (i : S ⟶ Y) [IsSeparated i] [LocallyOfFiniteType (D.p ≫ i)] :
    IsAffineHom D.p ∧ LocallyOfFiniteType D.p :=
  ⟨IsAffineHom.of_comp D.p i, locallyOfFiniteType_of_comp D.p i⟩

/-- On a place open the chart alone provides both projection hypotheses. -/
theorem node_projection_of_chart {L : IntermediateField ℚ ℂ} {s : List (𝓞 L)}
    {D : Atlas (placeOpen L s).toScheme} {U A B : Type}
    [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
    {d w k : ℕ} (T : Chart D U A B d w k) :
    IsAffineHom D.p ∧ LocallyOfFiniteType D.p := by
  have := Active.ChartFiniteType.projection_sft T
  exact ⟨Active.ChartFiniteType.projection_affine T, inferInstance⟩

#print axioms node_isAffineHom
#print axioms node_locallyOfFiniteType
#print axioms node_affine_finiteType
#print axioms node_affine_finiteType_baseChange
#print axioms node_isReduced_baseChange
#print axioms node_projection_of_atlas
#print axioms node_projection_of_chart

end Positive.Whole
