import GenusResidual40

/-! The obstruction simultaneous in all places and finite levels has dimension at least two. -/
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

include T in
/-- One node over the original K works for every embedding. Not only that node,
    but its complex base changes and *all* chosen quotient windows must have
    dimension strictly greater than one. The test includes level zero. -/
theorem higher_obstruction (ρ : K →+* ℂ) [IsSFT (pullback.fst (Sp.map ρ ≫ b) D.p)]
    (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b)))
    (hn : ¬ CertificateCondition D b) :
    ∃ (Z : Scheme.{0}) (z : Z ⟶ Sp K) (α : Z ⟶ D.U) (e : z ≫ b = α ≫ D.p)
      (_ : IsClosedImmersion (pullback.lift z α e)) (_ : AlgebraicGeometry.IsReduced Z)
      (_ : LocallyOfFiniteType z) (C : AtlasAction D α z) (M : NormalModification C), C.SaturatedConnected ∧
      NodeSaturated D α z ∧ 1 < topologicalKrullDim Z ∧ M.O = z.smoothLocus ∧ ¬ M.Complex ∧
      ∀ σ : K →+* ℂ, letI := ChartFiniteType.pullback_sft T (Sp.map σ ≫ b)
        1 < topologicalKrullDim (pullback z (Sp.map σ) : Scheme.{0}) ∧
        (∀ x, ¬ Detected (RelativeDiagonal.R₀ D (Sp.map σ ≫ b)) (fibreMap e σ x)) ∧
        ¬ LocalTarget (C.baseChange (IsPullback.of_hasPullback z (Sp.map σ))) ∧
        ∀ (L' : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map σ ≫ b))) (l : ℕ),
          Nonempty (PlaceSheet σ L' z α l) ∧ ∀ P : PlaceSheet σ L' z α l,
            1 < topologicalKrullDim P.Q.O.X ∧ ¬ QuotientTarget P.X.r ∧
              ¬ OpenTarget P.Q.O ∧ ¬ OpenTarget P.X.T.B.Z := by
  obtain ⟨ha,hft⟩ := node_projection_of_chart T
  obtain ⟨Z,z,α,e,hc,hr,haZ,ht,hd,C,hC,M,hm,bad⟩ := bad_connected T b hn
  have hs : NodeSaturated D α z := (nodeSaturated_iff D α z).mpr ⟨C.act,C.over,C.source⟩
  have dim : 1 < topologicalKrullDim Z := by
    apply lt_of_le_of_ne ((WithBot.one_le_iff_pos _).mpr hd)
    intro eq
    obtain ⟨⟨P⟩,ok⟩ := target_at_every_level T b ρ L 0 e eq.symm hs
    exact bad (P.complex_of_window M hm (window_of_quotient P.N P.ec P.C P.Q P.X.r (ok P)))
  refine ⟨Z,z,α,e,hc,hr,ht,C,M,hC,hs,dim,hm,bad,?_⟩
  intro σ
  let := ChartFiniteType.pullback_sft T (Sp.map σ ≫ b)
  have sq := IsPullback.of_hasPullback z (Sp.map σ)
  refine ⟨?_,invisible M hm e bad σ,fun h ↦ bad (complex_of_local M hm e sq h),?_⟩
  · obtain ⟨_,hsur,hfl⟩ := field_fpqc σ
    have := MorphismProperty.of_isPullback (P := @Surjective) sq.flip hsur
    have := MorphismProperty.of_isPullback (P := @Flat) sq.flip hfl
    exact lt_of_not_ge fun h ↦ dim.not_ge (curve_bound_down (pullback.fst z (Sp.map σ)) h)
  intro L' l
  refine ⟨⟨(exists_place_sheet (D := D) (b := b) (z := z) (α := α) σ L' e hd hs sq l).choose⟩,?_⟩
  intro P
  have fail : ¬ QuotientTarget P.X.r := fun h ↦
    bad (P.complex_of_window M hm (window_of_quotient P.N P.ec P.C P.Q P.X.r h))
  exact ⟨lt_of_le_of_ne ((WithBot.one_le_iff_pos _).mpr P.Q.pos)
    (fun h ↦ fail (target_of_curve_patch b P h.symm)),fail,
    mt (quotient_of_base P.X) fail,mt (quotient_of_model P.X) fail⟩

end Positive.Whole.ConnectedCurve
