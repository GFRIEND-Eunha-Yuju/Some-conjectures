import GenusEnumeration40

/-! Proposition 4.2 on all reduced saturated curve nodes, with no bound on the ambient dimension. -/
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
variable {ρ : K →+* ℂ} [IsSFT (pullback.fst (Sp.map ρ ≫ b) D.p)]
  {L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b))}
  {Z : Scheme.{0}} {z : Z ⟶ Sp K} {α : Z ⟶ D.U} {l : ℕ}

omit [NumberField K] in
/-- The obstruction vanishes for *every* sheet with a one-dimensional
    quotient window, even on higher-dimensional ambient nodes. -/
theorem target_of_curve_patch (P : PlaceSheet ρ L z α l)
    (d : topologicalKrullDim P.Q.O.X = 1) : QuotientTarget P.X.r := by
  by_contra hn
  have fail := vanishing_of_failure b P d hn
  exact fail.not_line (genus_zero_iso P.X.T.B.Z fail.dim fail.zero)

include T in
omit [NumberField K] in
theorem target_at_every_level (ρ : K →+* ℂ) [IsSFT (pullback.fst (Sp.map ρ ≫ b) D.p)]
    (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b))) (l : ℕ)
    (e : z ≫ b = α ≫ D.p) [IsClosedImmersion (pullback.lift z α e)] [AlgebraicGeometry.IsReduced Z]
    (hz : topologicalKrullDim Z = 1) (hs : NodeSaturated D α z) :
    Nonempty (PlaceSheet ρ L z α l) ∧ ∀ P : PlaceSheet ρ L z α l, QuotientTarget P.X.r := by
  obtain ⟨ha,hft⟩ := node_projection_of_chart T
  obtain ⟨haZ,hftZ,_⟩ := node_affine_finiteType e
  have hd : 0 < topologicalKrullDim Z := hz ▸ zero_lt_one
  have sq := IsPullback.of_hasPullback z (Sp.map ρ)
  refine ⟨⟨(exists_place_sheet (D := D) (b := b) (z := z) (α := α) ρ L e hd hs sq l).choose⟩,?_⟩
  intro P
  exact target_of_curve_patch b P (P.N.curve_patch P.ec P.C P.Q P.hQ (curve_field_pullback P.sq hz))

include T in
/-- A certificate for the original saturated arithmetic node. Neither
    geometric irreducibility nor action-connectedness is required. -/
theorem certificate_of_curve_node (ρ : K →+* ℂ) [IsSFT (pullback.fst (Sp.map ρ ≫ b) D.p)]
    (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b)))
    (e : z ≫ b = α ≫ D.p) [IsClosedImmersion (pullback.lift z α e)] [AlgebraicGeometry.IsReduced Z]
    (hz : topologicalKrullDim Z = 1) (hs : NodeSaturated D α z) : HasAtlasCertificate D α z := by
  obtain ⟨ha,hft⟩ := node_projection_of_chart T
  have := chart_qc T
  have := chart_qs T
  have := node_isAffineHom e
  obtain ⟨haZ,hftZ,_⟩ := node_affine_finiteType e
  have := mono_prod_lift_of_relative_closed e
  obtain ⟨A⟩ := atlasAction_of_saturated D α z (by
    intro P x y h₁ h₂
    apply (cancel_mono (prod.lift z α)).mp
    apply prod.hom_ext <;> simp only [Category.assoc, prod.lift_fst, prod.lift_snd,h₁,h₂]) hs
  obtain ⟨M,hM⟩ := A.normal_modification
  obtain ⟨⟨P⟩,ok⟩ := target_at_every_level T b ρ L 0 e hz hs
  exact M.certificate_of_complex e (P.complex_of_window M hM
    (window_of_quotient P.N P.ec P.C P.Q P.X.r (ok P)))
end Node

end Positive.Whole.ConnectedCurve
