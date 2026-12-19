import TestSeven55Geometry

noncomputable section
namespace Q478.TheoremSeven.Seven56
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry
open Q478.Branch Q478.Branch.Surface Q478.Branch.Surface.Resolution Q478.Branch.Surface.Sections
open Q478.Cone.QuotientModel Q478.Cone.QuotientModel.Resolution.ComplexCharts
open Positive Positive.PlaceInput Positive.Active Positive.Active.RelativeDiagonal Positive.PathGeneration
open Positive.Output.AtlasComparison Positive.Output.StackTransport Positive.Whole.Seven44
open Seven53 Seven54 Seven55
open scoped Classical TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 650000
set_option synthInstance.maxSize 6500
open Q478.Branch.Surface.Crossing

/-! The relative dimensions belong to the actual projections over the two-place
open. We work with *all* fields over Ground, not just the characteristic-zero
fibre used to define the period maps. -/

private def changeBase {X : Scheme.{0}} (p : X ⟶ Sp Ground)
    {K : Type} [Field K] (q : Sp K ⟶ Sp Ground) :
    pullback q p ≅ pullback (q ≫ baseIso.hom) (overOpen p) := by
  refine IsPullback.isoPullback (fst := pullback.fst q p) (snd := pullback.snd q p) ?_
  apply (IsPullback.of_hasPullback q p).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) baseIso
  · simp
  · simp
  · simp
  · exact (Category.id_comp _).symm

private theorem ofSpectrum {X : Scheme.{0}} {A : Type} [CommRing A] [IsDomain A]
    (e : Sp A ≅ X) : IsIntegral X ∧ topologicalKrullDim X = ringKrullDim A := by
  have : Nonempty X := (inferInstance : Nonempty (Sp A)).map e.hom
  refine ⟨isIntegral_of_isOpenImmersion e.inv, ?_⟩
  exact (IsHomeomorph.topologicalKrullDim_eq _ e.inv.homeomorph.isHomeomorph).trans
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A)

private def surfaceBase (K : Type) [Field K] [Algebra Ground K] :
    Sp (XRing K) ≅ pullback (Spec.algebraMap Ground K ≫ baseIso.hom) surfaceP :=
  (theorem_7_1_joint_normal.surfaceFibres K (algebraMap Ground K)).1.flip.isoPullback.trans
    (changeBase surfaceProjection (Spec.algebraMap Ground K))

set_option backward.isDefEq.respectTransparency true

private def coneBase (K : Type) [Field K] [Algebra Ground K] :
    Sp (K ⊗[Ground] QuotientRing) ≅ pullback (Spec.algebraMap Ground K ≫ baseIso.hom) coneP :=
  (pullbackSpecIso Ground K QuotientRing).symm.trans
    (changeBase coneProjection (Spec.algebraMap Ground K))

/-- Includes the fibres at finite places and their arbitrary field extensions.
The two integrality assertions ensure that these are pure dimensions. -/
theorem relative_dimensions (K : Type) [Field K] [Algebra Ground K] :
    let b : Sp K ⟶ Seven55.base := Spec.algebraMap Ground K ≫ baseIso.hom
    (IsIntegral (pullback b surfaceP) ∧ topologicalKrullDim ↥(pullback b surfaceP : Scheme.{0}) = 2 ∧
      ¬ IsIntegrallyClosed (XRing K)) ∧
    (IsIntegral (pullback b coneP) ∧ topologicalKrullDim ↥(pullback b coneP : Scheme.{0}) = 3 ∧
      IsIntegrallyClosed (K ⊗[Ground] QuotientRing)) := by
  have h := arithmetic_field_fibres K
  have : IsDomain (XRing K) := h.1.1
  have : IsDomain (K ⊗[Ground] QuotientRing) := h.2.1
  have hs := ofSpectrum (A := XRing K) (surfaceBase K)
  have hc := ofSpectrum (A := K ⊗[Ground] QuotientRing) (coneBase K)
  exact ⟨⟨hs.1,hs.2.trans h.1.2.2,h.1.2.1⟩,hc.1,hc.2.trans h.2.2.2,h.2.2.1⟩

set_option backward.isDefEq.respectTransparency false

/-- Both projections of each original complex atlas commute over Spec Ground,
not just over the arithmetic open of the rational number field. -/
theorem original_squares :
    IsPullback surfaceOpenJ.obj.π (uMap surfaceD atComplex)
      (Spec.algebraMap Ground ℂ) surfaceProjection ∧
    IsPullback coneOpenJ.obj.π (uMap coneD atComplex)
      (Spec.algebraMap Ground ℂ) coneProjection := by
  rw [← complexPoint_eq]
  constructor
  · apply (IsPullback.of_hasPullback Seven53.complexPoint surfaceProjection).of_iso
      surfaceCompare (Iso.refl _) (Iso.refl _) (Iso.refl _)
    · exact (Category.comp_id _).trans surface_compat.1.symm
    · exact (Category.comp_id _).trans surface_compat.2.symm
    · simp
    · simp
  · apply (IsPullback.of_hasPullback Seven53.complexPoint coneProjection).of_iso
      coneCompare (Iso.refl _) (Iso.refl _) (Iso.refl _)
    · exact (Category.comp_id _).trans cone_compat.1.symm
    · exact (Category.comp_id _).trans cone_compat.2.symm
    · simp
    · simp

/-- These are the very supports of the points in the two lifting tests. -/
def surfaceUnit (u : Groundˣ) := surfaceChart.hom.an surface_chart_over (sx u)
def coneUnit (u : Groundˣ) := coneChart.hom.an cone_chart_over (cx u)

theorem unit_specialization (u : Groundˣ) :
    (surfaceUnit u).val.hom ≫ uMap surfaceD atComplex = Spec.algebraMap ℚ ℂ ≫ surfaceAt u ∧
    (coneUnit u).val.hom ≫ uMap coneD atComplex = Spec.algebraMap ℚ ℂ ≫ PeriodJoint.genericAt u := by
  constructor
  · change ((sx u).val.hom ≫ surfaceIso.hom ≫ surfaceCompare.hom) ≫ uMap surfaceD atComplex = _
    rw [Category.assoc,Category.assoc,surface_compat.2,surface_over.2]
    exact (Joint.complexify_iff _ _).mp rfl
  · change ((cx u).val.hom ≫ coneIso.hom ≫ coneCompare.hom) ≫ uMap coneD atComplex = _
    rw [Category.assoc,Category.assoc,cone_compat.2,cone_over.2]
    exact (PeriodJoint.complexify_iff _ _).mp rfl

end Q478.TheoremSeven.Seven56
end
