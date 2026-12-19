import GenusWitness40
import GenusIsolated40

/-! Proposition 4.2 with its actual finite modification, on nodes of dimension one and on charts with at most residual curves. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Analytic OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open OAI.NumberTheory.EffectiveVojta Q478.External Q478.Cover Q478.Cover.BoundaryInertia
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open scoped Classical ENat TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
universe u v i
namespace Positive.Whole.ConnectedCurve
open OrderComparison TransverseOrders PathGeneration.LocalSystem BoundaryDetection Resolved
open LogPullback CurvePeriod
open NumberField ZeroJoin OAI.NumberTheory.Transcendence.Arith
open Positive.Output PlaceRaw PlaceDecode PlaceDecodeSearch PlaceInput PlaceCodes PlacePresentation PlaceCount
open Descent AtlasComparison AtlasYoneda StackTransport PlaceNormalize PlaceSyntax PlaceDeep
open HypothesisCut
attribute [local instance] NormalModification.qc PlaceSheet.affine PlaceSheet.ft PlaceSheet.closed
  PolarizedCover.addW PolarizedCover.modW PolarizedCover.normV PolarizedCover.modV PolarizedCover.finV
  PolarizedCover.count PolarizedCover.flagAction finiteReal WindowCompletion.sm WindowCompletion.proj
  WindowCompletion.inc WindowCompletion.integral SheetModel.integral SheetModel.proj SheetModel.smooth
  FinitePatch.irr FinitePatch.sm RealLocalLift.addW RealLocalLift.modW RealLocalLift.normV
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k) (b : Sp K ⟶ (placeOpen K s).toScheme)

section Node
variable {Z : Scheme.{0}} {z : Z ⟶ Sp K} {α : Z ⟶ D.U}

include T in
/-- The ambient chart can have arbitrary dimension.  The chosen modification
    on the finite extension of the given K-node is its normalization. -/
theorem proposition_4_2_curve_node (ρ : K →+* ℂ) [IsSFT (pullback.fst (Sp.map ρ ≫ b) D.p)]
    (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b)))
    (e : z ≫ b = α ≫ D.p) [IsClosedImmersion (pullback.lift z α e)] [AlgebraicGeometry.IsReduced Z]
    (hz : topologicalKrullDim Z = 1) (hs : NodeSaturated D α z) : HasNormalizedCertificate D α z := by
  obtain ⟨ha,hft⟩ := node_projection_of_chart T
  have := chart_qc T
  have := chart_qs T
  apply normalized_of_window e hs
  intro haZ hftZ C M hm
  obtain ⟨⟨P⟩,ok⟩ := target_at_every_level T b ρ L 0 e hz hs
  exact P.complex_of_window M hm
    (window_of_quotient P.N P.ec P.C P.Q P.X.r (ok P))

include T in
/-- Every positive-dimensional node, not only connected or irreducible nodes.
    The place for the remainder bound need not be the place for the lift. -/
theorem proposition_4_2_small_remainder (σ : K →+* ℂ) (small : SmallRemainder (D := D) b σ)
    (ρ : K →+* ℂ) [IsSFT (pullback.fst (Sp.map ρ ≫ b) D.p)]
    (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b)))
    (e : z ≫ b = α ≫ D.p) [IsClosedImmersion (pullback.lift z α e)] [AlgebraicGeometry.IsReduced Z]
    (pos : 0 < topologicalKrullDim Z) (hs : NodeSaturated D α z) : HasNormalizedCertificate D α z := by
  rcases small with dim | small
  · exact proposition_4_2_curve_node T b ρ L e (le_antisymm
      ((pullback.lift z α e).dim_le_of_locallyQuasiFinite.trans dim)
      ((WithBot.one_le_iff_pos _).mpr pos)) hs
  obtain ⟨ha,hft⟩ := node_projection_of_chart T
  have := chart_qc T
  have := chart_qs T
  apply normalized_of_window e hs
  intro haZ hftZ C M hm
  by_contra bad
  have hz := (residual_dimensions M hm e pos bad σ small).1
  obtain ⟨⟨P⟩,ok⟩ := target_at_every_level T b ρ L 0 e hz hs
  exact bad (P.complex_of_window M hm
    (window_of_quotient P.N P.ec P.C P.Q P.X.r (ok P)))
end Node
end Positive.Whole.ConnectedCurve
