import TestComponent53Detailed
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS OAI.NumberTheory.Vojta.Geometry
open Q478.External Q478.Cover Q478.Res Q478.Res.Glue Positive Positive.Active Positive.PathGeneration
open Positive.ResolutionGerms Positive.ResolutionFinite Positive.ResolutionArrows Positive.ResolutionAnalytic
open Positive.Whole Positive.Whole.ConnectedCurve Positive.Whole.Seven44 Positive.TransportAdapter
open NumberField ZeroJoin
open scoped Classical TensorProduct ENat
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
universe u v
namespace Positive.TheoremSix.Isolated.Normal50
open Normal46 FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading
open Positive.Output PlaceRaw PlaceDecode PlaceDecodeSearch PlaceInput PlaceCodes PlacePresentation PlaceCount
open Descent AtlasComparison AtlasYoneda StackTransport PlaceNormalize PlaceSyntax PlaceDeep
open HypothesisCut
local notation "s₀" => Sp.pt (RingHom.id ℂ)
open KltTopology KltGerm KltPrime KltFixed KltLocalFixed

open Positive.Whole.Split53

section Chart
variable {K : IntermediateField ℚ ℂ} {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k) (b : Sp K ⟶ (placeOpen K s).toScheme)

variable [NumberField K]

theorem chart_or_detailed_failure (ρ : K →+* ℂ)
    :
    letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ b)
    let J := RelativeDiagonal.J₀ D (Sp.map ρ ≫ b)
    topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0 →
    SevenPeriod J →
    CertificateCondition D b ∨ DetailedFailure D b ρ J := by
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ b)
  intro J dim hp
  obtain ⟨ha,hft⟩ := node_projection_of_chart T
  have := chart_qc T
  have := chart_qs T
  have : IsAffine (RelativeDiagonal.R₀ D (Sp.map ρ ≫ b)).U := ChartFiniteType.fiber_affine T _
  let P := RelativeDiagonal.scalarAtlas D (Sp.map ρ ≫ b)
  exact (certificates_or_failing_node ρ P dim hp).imp_right (FailingNode.detailed P dim hp)
end Chart
section Program
-- Keep the original representation, places, stack tests and chart in their input order.
variable (c : PlaceRaw.Input) (K : IntermediateField ℚ ℂ) [NumberField K] (rows : List (List (𝓞 K)))
  (d w k r : ℕ) (v : Fin w → ZeroJoin.Code) (p : Fin d → ZeroJoin.Code)
  (q : Fin k → ZeroJoin.Code) (E : Fin r → MvPolynomial (Fin k) (𝓞 K))
  (unitCode : Fin d → MvPolynomial (Fin k) (𝓞 K)) (invCode : Fin d → ZeroJoin.Code)
  (rep : PlaceRaw.Represents c K rows v p q E unitCode invCode)
  (S : Finset (FinPlace K)) (h : Presents S rows)
  (D : Atlas (placeOpen K (products rows)).toScheme)
  (F : Target.{v,u} (placeOpen K (products rows)).toScheme)
  [F.IsStack (Scheme.etaleTopology.over (placeOpen K (products rows)).toScheme)]
  [∀ X : Over (placeOpen K (products rows)).toScheme, IsGroupoid (Value F X)]
  (t : Tests F D) (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  (T : Chart D U A B d w k)
include rep

theorem program_or_detailed_failure :
    letI := coefficients T
    ∀ (_ : (fun j => readPoly T.l d (v j)) = T.P.relation)
      (H : OperationEquations T (fun j => MvPolynomial.aeval T.l (unitCode j))
        (fun j => MvPolynomial.aeval T.P.val (readPoly T.l d (invCode j)))
        (fun j => readJoin T.l d (p j))),
    letI : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
    ∀ (_ : T.SourceRep (fun j => readPoly T.l d (q j)))
      (_ : Ideal.span (Set.range E) = RingHom.ker (MvPolynomial.aeval (R := 𝓞 K) T.l)),
    ∀ (ρ : K →+* ℂ), letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
    let J := RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic)
    topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0 →
    SevenPeriod (RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic)) →
    (∃! l, PlaceBoundary.Answer program.{u,v} c T t.present h.generic l) ∨ DetailedFailure D h.generic ρ J := by
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE ρ
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
  intro J dim hp
  rcases chart_or_detailed_failure T h.generic ρ dim hp with good | bad
  · exact Or.inl (program_of_condition.{u,v} c K rows d w k r v p q E unitCode invCode rep
      S h D F t U A B T hv H hq hE good)
  exact Or.inr bad

theorem program_or_strict_interval (cov : HasBisectionCover D) :
    letI := coefficients T
    ∀ (_ : (fun j => readPoly T.l d (v j)) = T.P.relation)
      (H : OperationEquations T (fun j => MvPolynomial.aeval T.l (unitCode j))
        (fun j => MvPolynomial.aeval T.P.val (readPoly T.l d (invCode j)))
        (fun j => readJoin T.l d (p j))),
    letI : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
    ∀ (_ : T.SourceRep (fun j => readPoly T.l d (q j)))
      (_ : Ideal.span (Set.range E) = RingHom.ker (MvPolynomial.aeval (R := 𝓞 K) T.l)),
    ∀ (ρ : K →+* ℂ), letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
    let J := RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic)
    topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0 →
    SevenPeriod (RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic)) →
    (∃! l, PlaceBoundary.Answer program.{u,v} c T t.present h.generic l) ∨ StrictInterval J (topologicalKrullDim (RelativeDiagonal.R₀ D (Sp.map ρ ≫ h.generic)).U) := by
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE ρ
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
  intro J dim hp
  exact (program_or_detailed_failure.{u,v} c K rows d w k r v p q E unitCode invCode rep
    S h D F t U A B T hv H hq hE ρ dim hp).imp_right fun fail ↦ fail.strict cov
end Program

#print axioms chart_or_detailed_failure
#print axioms program_or_detailed_failure
#print axioms program_or_strict_interval
end Positive.TheoremSix.Isolated.Normal50
end
