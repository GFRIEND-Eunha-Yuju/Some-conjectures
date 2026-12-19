import TestPlaceDim45
import TestNodeDim45

/-! # Normalized certificates for arithmetic nodes of dimension ≤ 2

Here the ambient atlas may have arbitrary dimension. We use the actual
normalization over a finite extension of the original field. Neither the
choice of a component nor a certificate is supplied with the input. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External NumberField ZeroJoin
open Positive Positive.Active Positive.PathGeneration
open scoped Classical ENat
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
universe i
namespace Positive.Whole.ConnectedCurve
open Positive.Output PlaceRaw PlaceDecode PlaceDecodeSearch PlaceInput PlaceCodes PlacePresentation PlaceCount
open Descent AtlasComparison AtlasYoneda StackTransport PlaceNormalize PlaceSyntax PlaceDeep
open HypothesisCut
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k) (b : Sp K ⟶ (placeOpen K s).toScheme)
  (ρ : K →+* ℂ) [IsSFT (pullback.fst (Sp.map ρ ≫ b) D.p)]
  (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b)))
include T L

/-- Proposition 4.2 for a positive-dimensional node of dimension at most two,
including reducible nodes. A single complex place suffices. -/
theorem proposition_4_2_low_node {Z : Scheme.{0}} {z : Z ⟶ Sp K} {α : Z ⟶ D.U}
    (e : z ≫ b = α ≫ D.p) [IsClosedImmersion (pullback.lift z α e)] [AlgebraicGeometry.IsReduced Z]
    (pos : 0 < topologicalKrullDim Z) (hd : topologicalKrullDim Z ≤ 2) (hs : NodeSaturated D α z) :
    HasNormalizedCertificate D α z := by
  obtain ⟨ha,hft⟩ := node_projection_of_chart T
  obtain ⟨P,_,_,_⟩ := exists_place_sheet (D := D) (b := b) (z := z) (α := α) ρ L e pos hs
    (IsPullback.of_hasPullback z (Sp.map ρ)) 0
  exact normalized_of_endpoint T b ρ L e hs P (place_positive_low P ((place_dim_le P).trans hd))

/-- One can impose the chart bound before choosing an embedding into ℂ. -/
theorem certificates_of_generic_surface
    (hd : topologicalKrullDim (pullback b D.p : Scheme.{0}) ≤ 2) : CertificateCondition D b := by
  intro Z z α e hc hr pos hs
  exact (proposition_4_2_low_node T b ρ L e pos (node_dim_le_two hd e) hs).forget

/-- The dimension bound may be verified at a place unrelated to the lift. -/
theorem certificates_of_any_surface_place (σ : K →+* ℂ)
    (hd : topologicalKrullDim (pullback (Sp.map σ ≫ b) D.p : Scheme.{0}) ≤ 2) :
    CertificateCondition D b :=
  certificates_of_generic_surface T b ρ L (generic_surface_bound b D.p σ hd)

#print axioms proposition_4_2_low_node
#print axioms certificates_of_generic_surface
#print axioms certificates_of_any_surface_place
end Positive.Whole.ConnectedCurve
end
