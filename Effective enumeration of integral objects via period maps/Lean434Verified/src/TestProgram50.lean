import TestNormal50Exclude

/-! # Ramification and termination of the original program

The local alternative is used only at singular centres over which a complete
exceptional curve persists. No resolution, quotient, local test or model
is passed to the partial recursive program. The disjunction is genuinely
additional: this is not termination on every normal surface.
-/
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

/-- Only singular centres carrying a persistent curve need to be tested. -/
def CurveTests {R : Atlas (Sp ℂ)} (J : ComplexAtlas R) : Prop :=
  ∀ x : J.reduced.obj.ratPt, x.val.support ∉ J.reduced.obj.π.smoothLocus → CurveAt J x →
    SplitAt J x ∨ ∀ n : ℕ, n.Prime → MildAt J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π x n

theorem LocalTests.curves {R : Atlas (Sp ℂ)} {J : ComplexAtlas R}
    (tests : LocalTests J) : CurveTests J := fun x hx _ => tests x hx

theorem RamifiedCurve.not_curveTests {R : Atlas (Sp ℂ)} {J : ComplexAtlas R}
    (h : RamifiedCurve J) (hn : nnNormal J.reduced.obj.X) : ¬ CurveTests J := by
  intro tests
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  obtain ⟨_,dim,_,x,hx,c,det,n,hp,bad⟩ := h
  rcases tests x hx c with split | mild
  · exact det.not_split hn dim.le split
  · exact bad.not_mild hn dim.le (mild n hp)

section Chart
variable {K : IntermediateField ℚ ℂ} {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k) (b : Sp K ⟶ (placeOpen K s).toScheme)

variable [NumberField K]

theorem chart_of_curve_tests (ρ : K →+* ℂ)
    (hn : nnNormal (RelativeDiagonal.R₀ D (Sp.map ρ ≫ b)).U)
    (hd : topologicalKrullDim (RelativeDiagonal.R₀ D (Sp.map ρ ≫ b)).U ≤ 2) :
    letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ b)
    SevenPeriod (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b)) →
    (RamifiedCurve (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b)) →
      CurveTests (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b)) ∨ ProjectiveSurfaceNodes D b) →
    CertificateCondition D b := by
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ b)
  intro hp work
  obtain ⟨ha,hft⟩ := node_projection_of_chart T
  have := chart_qc T
  have := chart_qs T
  have : IsAffine (RelativeDiagonal.R₀ D (Sp.map ρ ≫ b)).U := ChartFiniteType.fiber_affine T _
  rcases certificates_or_ramified ρ (RelativeDiagonal.scalarAtlas D (Sp.map ρ ≫ b))
      (normal_reduction hn) hd hp with ok | bad
  · exact ok
  rcases work bad with tests | nodes
  · exact (bad.not_curveTests (normal_reduction hn) tests).elim
  · exact condition_of_persistent_surface_nodes ρ (RelativeDiagonal.scalarAtlas D (Sp.map ρ ≫ b))
      (normal_reduction hn) hd hp (fun _ => nodes)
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

theorem program_of_curve_tests :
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
    (RamifiedCurve (RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic)) →
      CurveTests (RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic)) ∨
        ProjectiveSurfaceNodes D h.generic) →
    ∃! l, PlaceBoundary.Answer program.{u,v} c T t.present h.generic l := by
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE ρ
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
  intro hn hd hp hw
  exact program_of_condition.{u,v} c K rows d w k r v p q E unitCode invCode rep S h D F t U A B T
    hv H hq hE (chart_of_curve_tests T h.generic ρ hn hd hp hw)
end Program

#print axioms program_of_curve_tests
end Positive.TheoremSix.Isolated.Normal50
end
