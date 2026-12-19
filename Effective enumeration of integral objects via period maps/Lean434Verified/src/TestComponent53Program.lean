import TestComponent53Node

/-! # Obstructions to exact enumeration on the original atlas
The failure alternative remembers a connected arithmetic node, its action,
the chosen place, and the dimension interval on the complex fibre. -/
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

namespace Positive.Whole.Split53
open Positive.TheoremSix.Isolated Normal46 Normal50 Component51 Component52 HypothesisCut
variable {S : Scheme.{0}} {K : IntermediateField ℚ ℂ} {D : Atlas S} {b : Sp K ⟶ S}
  {R : Atlas (Sp ℂ)} {J : ComplexAtlas R}

/-- A failing node for the input, not a counterexample on another scheme. -/
def FailingNode (D : Atlas S) (b : Sp K ⟶ S) (ρ : K →+* ℂ) (J : ComplexAtlas R) : Prop :=
  ∃ (Z : Scheme.{0}) (z : Z ⟶ Sp K) (a : Z ⟶ D.U) (e : z ≫ b = a ≫ D.p)
    (_ : IsClosedImmersion (pullback.lift z a e)) (_ : AlgebraicGeometry.IsReduced Z)
    (hz : LocallyOfFiniteType z) (A : AtlasAction D a z), A.SaturatedConnected ∧
    0 < topologicalKrullDim Z ∧ ¬ HasAtlasCertificate D a z ∧
    2 < topologicalKrullDim (pullback z (Sp.map ρ) : Scheme.{0}) ∧
    topologicalKrullDim (pullback z (Sp.map ρ) : Scheme.{0}) ≤ topologicalKrullDim R.U ∧
    (FailedWindow J (topologicalKrullDim (pullback z (Sp.map ρ) : Scheme.{0})) ∨
      (letI := hz; PersistentSingularities A))

variable [NumberField K] [GroupoidLaws D] [IsAffineHom D.p] [LocallyOfFiniteType D.p]
  [QuasiCompact D.t] [QuasiSeparated D.t]

theorem certificates_or_failing_node [IsAffine R.U] (ρ : K →+* ℂ)
    (P : RelativeScalarAtlas D (Sp.map ρ ≫ b) J)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hp : SevenPeriod J) : CertificateCondition D b ∨ FailingNode D b ρ J := by
  by_cases problem : FailingNode D b ρ J
  · exact Or.inr problem
  left
  apply Component51.condition_iff_connected.mpr
  intro Z z a e hclosed hred pos A hconn
  by_contra fail
  have ft := node_locallyOfFiniteType e
  have high : 2 < topologicalKrullDim (pullback z (Sp.map ρ) : Scheme.{0}) :=
    lt_of_not_ge fun hd ↦ fail (certificate_of_surface_node ρ P dim hp e pos A hd)
  refine problem ⟨Z,z,a,e,hclosed,hred,ft,A,hconn,pos,fail,high,?_,
    (certificate_or_obstruction ρ P dim hp e pos A).resolve_left fail⟩
  let u := pullback.fst z (Sp.map ρ)
  let π := pullback.snd z (Sp.map ρ)
  have sz := IsPullback.of_hasPullback z (Sp.map ρ)
  have ec : π ≫ Sp.map ρ ≫ b = (u ≫ a) ≫ D.p := by
    rw [← Category.assoc,← sz.w,Category.assoc,e,Category.assoc]
  have := node_relative_closed_baseChange e sz ec
  let j := pullback.lift π (u ≫ a) ec ≫ P.base.isoPullback.inv
  exact j.dim_le_of_locallyQuasiFinite

#print axioms certificates_or_failing_node
end Positive.Whole.Split53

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

theorem chart_or_failing_node (ρ : K →+* ℂ)
    :
    letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ b)
    let J := RelativeDiagonal.J₀ D (Sp.map ρ ≫ b)
    topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0 →
    SevenPeriod J →
    CertificateCondition D b ∨ FailingNode D b ρ J := by
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ b)
  intro J dim hp
  obtain ⟨ha,hft⟩ := node_projection_of_chart T
  have := chart_qc T
  have := chart_qs T
  have : IsAffine (RelativeDiagonal.R₀ D (Sp.map ρ ≫ b)).U := ChartFiniteType.fiber_affine T _
  exact certificates_or_failing_node ρ (RelativeDiagonal.scalarAtlas D (Sp.map ρ ≫ b))
    dim hp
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

theorem program_or_failing_node :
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
    (∃! l, PlaceBoundary.Answer program.{u,v} c T t.present h.generic l) ∨ FailingNode D h.generic ρ J := by
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE ρ
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
  intro J dim hp
  rcases chart_or_failing_node T h.generic ρ dim hp with good | bad
  · exact Or.inl (program_of_condition.{u,v} c K rows d w k r v p q E unitCode invCode rep
      S h D F t U A B T hv H hq hE good)
  exact Or.inr bad
end Program

#print axioms chart_or_failing_node
#print axioms program_or_failing_node
end Positive.TheoremSix.Isolated.Normal50
end
