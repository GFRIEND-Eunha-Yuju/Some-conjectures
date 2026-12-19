import TestComponent52Failure
import TestComponent52Extension
import TestComponent52Program

/-! # Normal surfaces: eliminate the geometric obstruction
Only the original period map has finite fibres. In particular no hypothesis
on finite fibres of the composite with the resolution is passed to the program. -/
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

namespace Positive.Whole.Component52
open Positive.TheoremSix.Isolated Normal46 Normal50 Component51 AtlasAction.ArithmeticStage
variable {S : Scheme.{0}} {K : IntermediateField ℚ ℂ} {D : Atlas S} {b : Sp K ⟶ S}
  {R : Atlas (Sp ℂ)} {J : ComplexAtlas R}


theorem no_sheet_obstruction [GroupoidLaws D] [IsAffine R.U] {c : Sp ℂ ⟶ S}
    (P : RelativeScalarAtlas D c J) (hn : nnNormal J.reduced.obj.X)
    (hd : topologicalKrullDim R.U ≤ 2) (hp : SevenPeriod J) : ¬ SheetObstruction D J P.u := by
  intro h
  obtain ⟨Y,ρ,T,O,A,g,τ,j,wj,ft,smooth,_,_,_,_,op,dj,_,_,_,fτ,eτ,_,_,ret,bad⟩ :=
    obstruction_forces_failure P hn hd hp h
  exact bad (extend_of_returns g τ j wj ret)

variable [NumberField K] [GroupoidLaws D] [IsAffineHom D.p] [LocallyOfFiniteType D.p]
  [QuasiCompact D.t] [QuasiSeparated D.t]

theorem certificates_of_normal_surface [IsAffine R.U] (ρ : K →+* ℂ)
    (P : RelativeScalarAtlas D (Sp.map ρ ≫ b) J) (hn : nnNormal J.reduced.obj.X)
    (hd : topologicalKrullDim R.U ≤ 2) (hp : SevenPeriod J) : CertificateCondition D b := by
  exact (certificates_or_obstruction ρ P hn hd hp).resolve_right
    (fun bad ↦ no_sheet_obstruction P hn hd hp bad.2)

#print axioms no_sheet_obstruction
#print axioms certificates_of_normal_surface
end Positive.Whole.Component52

namespace Positive.TheoremSix.Isolated.Normal50
open Normal46 FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading
open Positive.Output PlaceRaw PlaceDecode PlaceDecodeSearch PlaceInput PlaceCodes PlacePresentation PlaceCount
open Descent AtlasComparison AtlasYoneda StackTransport PlaceNormalize PlaceSyntax PlaceDeep
open HypothesisCut
local notation "s₀" => Sp.pt (RingHom.id ℂ)
open KltTopology KltGerm KltPrime KltFixed KltLocalFixed

open Positive.Whole.Component51 Positive.Whole.Component52

section Chart
variable {K : IntermediateField ℚ ℂ} {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k) (b : Sp K ⟶ (placeOpen K s).toScheme)

variable [NumberField K]

theorem chart_normal_surface (ρ : K →+* ℂ)
    (hn : nnNormal (RelativeDiagonal.R₀ D (Sp.map ρ ≫ b)).U)
    (hd : topologicalKrullDim (RelativeDiagonal.R₀ D (Sp.map ρ ≫ b)).U ≤ 2) :
    letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ b)
    SevenPeriod (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b)) →
    CertificateCondition D b := by
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ b)
  intro hp
  obtain ⟨ha,hft⟩ := node_projection_of_chart T
  have := chart_qc T
  have := chart_qs T
  have : IsAffine (RelativeDiagonal.R₀ D (Sp.map ρ ≫ b)).U := ChartFiniteType.fiber_affine T _
  exact certificates_of_normal_surface ρ (RelativeDiagonal.scalarAtlas D (Sp.map ρ ≫ b))
    (normal_reduction hn) hd hp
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

theorem theorem_6_1_normal_surface :
    letI := coefficients T
    ∀ (_ : (fun j => readPoly T.l d (v j)) = T.P.relation)
      (H : OperationEquations T (fun j => MvPolynomial.aeval T.l (unitCode j))
        (fun j => MvPolynomial.aeval T.P.val (readPoly T.l d (invCode j)))
        (fun j => readJoin T.l d (p j))),
    letI : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
    ∀ (_ : T.SourceRep (fun j => readPoly T.l d (q j)))
      (_ : Ideal.span (Set.range E) = RingHom.ker (MvPolynomial.aeval (R := 𝓞 K) T.l)),
    ∀ (ρ : K →+* ℂ), letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
    nnNormal (RelativeDiagonal.R₀ D (Sp.map ρ ≫ h.generic)).U →
    topologicalKrullDim (RelativeDiagonal.R₀ D (Sp.map ρ ≫ h.generic)).U ≤ 2 →
    SevenPeriod (RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic)) →
    (∃! l, PlaceBoundary.Answer program.{u,v} c T t.present h.generic l) := by
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE ρ
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
  intro hn hd hp
  exact program_of_condition.{u,v} c K rows d w k r v p q E unitCode invCode rep
    S h D F t U A B T hv H hq hE (chart_normal_surface T h.generic ρ hn hd hp)
end Program

#print axioms chart_normal_surface
#print axioms theorem_6_1_normal_surface
end Positive.TheoremSix.Isolated.Normal50
end
