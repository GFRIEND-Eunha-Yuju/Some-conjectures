import TestSeven55Locus

noncomputable section
namespace Q478.TheoremSeven.Seven55
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry
open Q478.Branch Q478.Branch.Surface Q478.Branch.Surface.Resolution Q478.Cone.QuotientModel
open Positive Positive.PlaceInput Positive.Active Positive.Active.RelativeDiagonal Positive.PathGeneration
open Positive.Output.AtlasComparison Positive.Output.StackTransport Positive.Whole.Seven44 Seven53
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 650000
set_option synthInstance.maxSize 6500
open Q478.Branch.Surface.Sections
open Positive.Output.AtlasYoneda
open Q478.Cone.QuotientModel.Resolution.ComplexCharts

/-! # Arithmetic morphisms and the two different sharpness classes
The normal lower bound also rules out normality of the very surface atlas
used for the reduced lower bound. -/

private theorem over_open_properties {A : Type} [CommRing A] (f : Ground →+* A)
    (hf : f.FaithfullyFlat ∧ f.FinitePresentation) :
    Flat (overOpen (Sp.map f)) ∧ Surjective (overOpen (Sp.map f)) ∧
      LocallyOfFinitePresentation (overOpen (Sp.map f)) := by
  obtain ⟨hflat, hsurj⟩ := RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp hf.1
  have : Flat (Sp.map f) :=
    (HasRingHomProperty.Spec_iff (P := @Flat) (φ := CommRingCat.ofHom f)).mpr hflat
  have : Surjective (Sp.map f) := ⟨hsurj⟩
  have : LocallyOfFinitePresentation (Sp.map f) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)
      (φ := CommRingCat.ofHom f)).mpr hf.2
  unfold overOpen
  exact ⟨inferInstance, inferInstance, inferInstance⟩

theorem arithmetic_morphisms :
    (Flat surfaceP ∧ Surjective surfaceP ∧ LocallyOfFinitePresentation surfaceP) ∧
    (Flat coneP ∧ Surjective coneP ∧ LocallyOfFinitePresentation coneP) := by
  obtain ⟨hs,ht⟩ := arithmetic_flat_presented
  have hs' := over_open_properties _ hs
  have ht' := over_open_properties _ ht
  exact ⟨hs', ht'⟩

private theorem integral_transport {X Y : Scheme.{0}} (e : X ≅ Y) [IsIntegral X] : IsIntegral Y := by
  have : Nonempty Y := (inferInstance : Nonempty X).map e.hom
  exact isIntegral_of_isOpenImmersion e.inv

theorem integral_fibres : IsIntegral (R₀ surfaceD atComplex).U ∧ IsIntegral (R₀ coneD atComplex).U := by
  have := Fibre.complex_resolution.integralTarget
  have := Singularity.fibre_integral
  exact ⟨integral_transport surfaceChart, integral_transport coneChart⟩

theorem surface_not_normal : ¬ nnNormal (R₀ surfaceD atComplex).U := by
  intro hn
  have h := normal_lower_bound K₀ rows excluded presentation surfaceD (points surfaceP)
    (identityTests surfaceP) embedding hn surface_period surface_classes
  have h32 : (3 : WithBot ℕ∞) ≤ 2 := h.trans open_dimensions.1.le
  have hlt : (2 : ℕ∞) < 3 := by norm_num
  exact (not_le_of_gt (WithBot.coe_lt_coe.mpr hlt)) (by simpa using h32)

/-- The reduced and normal strata are witnessed on the actual complex atlases,
not inferred merely from the labels of the two dimension bounds. -/
theorem sharp_examples :
    (PresentedInfinite surfaceP presentation.generic ∧ SevenPeriod surfaceOpenJ ∧
      AlgebraicGeometry.IsReduced (R₀ surfaceD atComplex).U ∧
      ¬ nnNormal (R₀ surfaceD atComplex).U ∧ topologicalKrullDim (R₀ surfaceD atComplex).U = 2) ∧
    (PresentedInfinite coneP presentation.generic ∧ SevenPeriod coneOpenJ ∧
      nnNormal (R₀ coneD atComplex).U ∧ topologicalKrullDim (R₀ coneD atComplex).U = 3) := by
  have := integral_fibres.1
  exact ⟨⟨sharp_on_place_open.1.1, sharp_on_place_open.1.2.1, inferInstance,
    surface_not_normal, sharp_on_place_open.1.2.2⟩, sharp_on_place_open.2⟩

end Q478.TheoremSeven.Seven55
end
