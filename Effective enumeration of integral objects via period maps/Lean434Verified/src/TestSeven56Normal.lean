import TestSeven56Relative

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
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 650000
set_option synthInstance.maxSize 6500

/-! Normality at the scheme level, including the arithmetic total spaces
and the actual base changes over Spec Z[1/6]. -/
open private ofSpectrum from TestSeven56Relative

private theorem normal_iff {A : Type} [CommRing A] [IsDomain A] {X : Scheme.{0}}
    (e : Sp A ≅ X) : nnNormal X ↔ IsIntegrallyClosed A := by
  constructor
  · intro hn
    have h := nnNormal_of_open e.hom hn
    apply IsIntegrallyClosed.of_localization_maximal
    intro p _ hp
    let x : PrimeSpectrum A := ⟨p,inferInstance⟩
    have : IsIntegrallyClosed ((Sp A).Os x) := (h x).2
    exact IsIntegrallyClosed.of_equiv (Sp.osEquiv x)
  · intro h
    apply nnNormal_of_open e.inv
    intro x
    have : x.asIdeal.IsPrime := x.isPrime
    have : IsIntegrallyClosed (Localization.AtPrime x.asIdeal) :=
      isIntegrallyClosed_of_isLocalization _ _ x.asIdeal.primeCompl_le_nonZeroDivisors
    exact ⟨inferInstance, IsIntegrallyClosed.of_equiv (Sp.osEquiv x).symm⟩

theorem total_spaces :
    (IsAffine surfaceD.U ∧ IsIntegral surfaceD.U ∧ ¬ nnNormal surfaceD.U) ∧
    (IsAffine coneD.U ∧ IsIntegral coneD.U ∧ nnNormal coneD.U) := by
  have : IsDomain (XRing Ground) := theorem_7_1_explicit.1.1
  have : IsDomain QuotientRing := theorem_7_1_explicit.2.1.1
  have s := normal_iff (A := XRing Ground) (Iso.refl (Sp (XRing Ground)))
  have c := normal_iff (A := QuotientRing) (Iso.refl (Sp QuotientRing))
  exact ⟨⟨surface_affine,inferInstanceAs (IsIntegral (Sp (XRing Ground))),
      (not_congr s).mpr theorem_7_1_explicit.1.2.1⟩,
    cone_affine,inferInstanceAs (IsIntegral (Sp QuotientRing)),c.mpr theorem_7_1_explicit.2.1.2.1⟩

set_option backward.isDefEq.respectTransparency true

/-- No restriction on the residue characteristic or on the extension of
residue fields beyond having an actual map from the ground ring. -/
theorem all_fibres (K : Type) [Field K] (i : Ground →+* K) :
    (IsIntegral (pullback (Sp.map i) surfaceProjection) ∧
      ¬ nnNormal (pullback (Sp.map i) surfaceProjection) ∧
      topologicalKrullDim ↥(pullback (Sp.map i) surfaceProjection : Scheme.{0}) = 2) ∧
    (IsIntegral (pullback (Sp.map i) coneProjection) ∧
      nnNormal (pullback (Sp.map i) coneProjection) ∧
      topologicalKrullDim ↥(pullback (Sp.map i) coneProjection : Scheme.{0}) = 3) := by
  let := i.toAlgebra
  have h := arithmetic_field_fibres K
  have : IsDomain (XRing K) := h.1.1
  have : IsDomain (K ⊗[Ground] QuotientRing) := h.2.1
  let e := (theorem_7_1_joint_normal.surfaceFibres K i).1.flip.isoPullback
  let f := (pullbackSpecIso Ground K QuotientRing).symm
  have hs := ofSpectrum (A := XRing K) e
  have hc := ofSpectrum (A := K ⊗[Ground] QuotientRing) f
  exact ⟨⟨hs.1,(not_congr (normal_iff (A := XRing K) e)).mpr h.1.2.1,hs.2.trans h.1.2.2⟩,
    hc.1,(normal_iff (A := K ⊗[Ground] QuotientRing) f).mpr h.2.2.1,hc.2.trans h.2.2.2⟩

end Q478.TheoremSeven.Seven56
end
