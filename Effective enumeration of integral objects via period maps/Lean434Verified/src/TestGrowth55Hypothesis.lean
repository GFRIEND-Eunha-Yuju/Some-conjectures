import TestGrowth55Isolated

/-! Proposition 4.2 and the uniform machines of §§3,5,6 (isolated case). -/
noncomputable section
set_option autoImplicit false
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
open Q478.Twelve.PeriodFrames Q478.Hodge SelectedFrame.Restriction
attribute [local instance] RealLocalLift.modV RealLocalLift.finV RealLocalLift.count
  SelectedFrame.Restriction.top discreteGL discreteGL_spec FinitePatch.ne FinitePatch.inc

section
variable {S Z : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {K : IntermediateField ℚ ℂ} {b : Sp K ⟶ S}
  {ρ : K →+* ℂ} [IsSFT (pullback.fst (Sp.map ρ ≫ b) D.p)]
  {L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b))}
  {z : Z ⟶ Sp K} {α : Z ⟶ D.U} {l : ℕ} (P : PlaceSheet ρ L z α l)
local notation "F₀" => P.N.frameOn P.ec P.C P.Q P.hQ L.cover
local notation "c₀" => PureFrameTate.selected_compatible L.charts F₀

/-- A prescribed starting level is harmless: refine its finite quotient. -/
theorem positive_on_place : PlacePositive P :=
  P.X.r.positive_endpoint c₀ P.X.W P.X.T.q
end

section Atlas
variable {S Z : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  [IsAffineHom D.p] [LocallyOfFiniteType D.p] [QuasiCompact D.t] [QuasiSeparated D.t]
  {K : IntermediateField ℚ ℂ} [NumberField K] {b : Sp K ⟶ S}
  (ρ : K →+* ℂ) [IsSFT (pullback.fst (Sp.map ρ ≫ b) D.p)]
  (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b)))
  {z : Z ⟶ Sp K} {α : Z ⟶ D.U}
include L

/-- Proposition 4.2. The finite modification is the normalization of the
node after a finite field extension; the initial level is internal. -/
theorem proposition_4_2 (e : z ≫ b = α ≫ D.p)
    [IsClosedImmersion (pullback.lift z α e)] [AlgebraicGeometry.IsReduced Z]
    (hd : 0 < topologicalKrullDim Z) (hs : NodeSaturated D α z) :
    HasNormalizedCertificate D α z := by
  obtain ⟨P,_⟩ := exists_place_sheet (D := D) (b := b) (z := z) (α := α) ρ L e hd hs
    (IsPullback.of_hasPullback z (Sp.map ρ)) 0
  apply normalized_of_window e hs
  intro haZ hftZ C M hm
  exact P.complex_of_window M hm (window_of_quotient P.N P.ec P.C P.Q P.X.r
    (quotient_of_place_positive P (positive_on_place P)))

/-- The geometric input to §3.2, independent of every arithmetic solver. -/
theorem condition_of_local_lift : CertificateCondition D b := by
  intro Z z α e hc hr hd hs
  exact (proposition_4_2 (D := D) ρ L e hd hs).forget
end Atlas

/-- Reuse the given machine unchanged on the §5.1 input class. -/
theorem lifts_of_certificates {g : PlaceRaw.Input →. Reply}
    (hg : EnumeratesWithCertificates.{u,v} g) : EnumeratesWithLift.{u,v,i} g (fun _ => True) := by
  intro c K _ rows d w k r v p q E unitCode invCode rep S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE lift
  obtain ⟨ρ,L,_⟩ := lift
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
  obtain ⟨ha,hft⟩ := node_projection_of_chart T
  have := chart_qc T
  have := chart_qs T
  exact hg c K rows d w k r v p q E unitCode invCode rep S h D F t U A B T hv H hq hE
    (condition_of_local_lift ρ L)

open Q478.Res Q478.Res.Glue Positive.ResolutionGerms Positive.ResolutionFinite
open Positive.ResolutionArrows Positive.ResolutionAnalytic
open Positive.Whole.Seven44 Positive.TheoremSix.Isolated.Normal50
/-- The period, the resolution, the embedding and the singular-locus test are promises. -/
def EnumeratesAfterResolution (g : PlaceRaw.Input →. Reply)
    (test : ∀ {R : Atlas (Sp ℂ)}, ComplexAtlas R → Prop) : Prop :=
  ∀ (c : PlaceRaw.Input) (K : IntermediateField ℚ ℂ) [NumberField K] (rows : List (List (𝓞 K)))
      (d w k r : ℕ) (v : Fin w → ZeroJoin.Code) (p : Fin d → ZeroJoin.Code)
      (q : Fin k → ZeroJoin.Code) (E : Fin r → MvPolynomial (Fin k) (𝓞 K))
      (unitCode : Fin d → MvPolynomial (Fin k) (𝓞 K)) (invCode : Fin d → ZeroJoin.Code)
      (_ : PlaceRaw.Represents c K rows v p q E unitCode invCode)
      (S : Finset (FinPlace K)) (h : Presents S rows)
      (D : Atlas (placeOpen K (products rows)).toScheme)
      (F : Target.{v,u} (placeOpen K (products rows)).toScheme)
      [F.IsStack (Scheme.etaleTopology.over (placeOpen K (products rows)).toScheme)]
      [∀ X : Over (placeOpen K (products rows)).toScheme, IsGroupoid (Value F X)]
      (t : Tests F D) (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
      (T : Chart D U A B d w k),
      letI := coefficients T
      ∀ (_ : (fun j => readPoly T.l d (v j)) = T.P.relation)
        (H : OperationEquations T (fun j => MvPolynomial.aeval T.l (unitCode j))
          (fun j => MvPolynomial.aeval T.P.val (readPoly T.l d (invCode j)))
          (fun j => readJoin T.l d (p j))),
      letI : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
      ∀ (_ : T.SourceRep (fun j => readPoly T.l d (q j)))
        (_ : Ideal.span (Set.range E) = RingHom.ker (MvPolynomial.aeval (R := 𝓞 K) T.l)),
      (∃ ρ : K →+* ℂ, letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
        let J := RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic)
        SevenPeriod J ∧ test J) → ∃! l, PlaceBoundary.Answer g c T t.present h.generic l

def isolatedLocus {R : Atlas (Sp ℂ)} (J : ComplexAtlas R) : Prop :=
  letI : IsSFT J.reduced.obj.π := J.reduced.objFT
  topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0

theorem isolated_of_certificates {g : PlaceRaw.Input →. Reply}
    (hg : EnumeratesWithCertificates.{u,v} g) : EnumeratesAfterResolution.{u,v} g isolatedLocus := by
  intro c K _ rows d w k r v p q E unitCode invCode rep S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE lift
  obtain ⟨ρ,hp,dim⟩ := lift
  exact hg c K rows d w k r v p q E unitCode invCode rep S h D F t U A B T hv H hq hE
    (isolated_chart_condition T h.generic ρ dim hp)

/-- The same partial recursive program for §3.2, §5.1 and the isolated
alternative in §6.1. This proof compiles the arithmetic solver supplied by h. -/
theorem enumeration_from_hypothesis (h : Hypothesis21) :
    ∃ g : PlaceRaw.Input →. Reply, Partrec g ∧ Partrec (count (answers g)) ∧
      EnumeratesWithCertificates.{u,v} g ∧ EnumeratesWithLift.{u,v,i} g (fun _ => True) ∧
      EnumeratesAfterResolution.{u,v} g isolatedLocus := by
  obtain ⟨cut,hrec,hcut⟩ := h.cutsTarget
  obtain ⟨g,hg,hc,he⟩ := certificate_enumeration_of_cut.{u,v} cut hrec hcut
  exact ⟨g,hg,hc,he,lifts_of_certificates he,isolated_of_certificates he⟩

#print axioms positive_on_place
#print axioms proposition_4_2
#print axioms condition_of_local_lift
#print axioms lifts_of_certificates
#print axioms isolated_of_certificates
#print axioms enumeration_from_hypothesis
end Positive.Whole.ConnectedCurve
end
