import GenusClassification40
import GenusDescent40

/-! The program for charts of dimension at most one. Its only geometric
promise is a real local lift on that chart. No classification, target,
separating differential or local projection is part of the input. -/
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

variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k) (b : Sp K ⟶ (placeOpen K s).toScheme)

omit [NumberField K] in
/-- The genus-zero alternative is impossible, even without the additional
    upper bound on the degree of the canonical line. -/
theorem connected_targets_of_curve_lift (dim : topologicalKrullDim (pullback b D.p : Scheme.{0}) ≤ 1)
    (ρ : K →+* ℂ) [IsSFT (pullback.fst (Sp.map ρ ≫ b) D.p)]
    (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b))) : ConnectedTargets.{i} T b := by
  refine (connected_or_genus_zero T b dim ρ L).resolve_right ?_
  rintro ⟨Y,hI,hS,hP,hd,hz,_,hn⟩
  exact hn (genus_zero_iso Y hd hz)

include T in
theorem certificate_of_curve_lift (dim : topologicalKrullDim (pullback b D.p : Scheme.{0}) ≤ 1)
    (ρ : K →+* ℂ) [IsSFT (pullback.fst (Sp.map ρ ≫ b) D.p)]
    (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b))) : CertificateCondition D b :=
  condition_of_connected_targets T b (connected_targets_of_curve_lift T b dim ρ L)

/-- One partial recursive program, with unique exact output, for the
    dimension-at-most-one restriction of the local period promise. -/
theorem curve_lift_enumeration :
    ∃ g : PlaceRaw.Input →. Reply, Partrec g ∧ Partrec (count (answers g)) ∧
      EnumeratesWithCertificates.{u,v} g ∧
      EnumeratesWithLift.{u,v,i} g (fun {D} {_} _ => topologicalKrullDim D.U ≤ 1) := by
  obtain ⟨g,hg,hc,he,_⟩ := node_sheet_enumeration.{u,v,i}
  refine ⟨g,hg,hc,he,?_⟩
  intro c K _ rows d w k r v p q E unitCode invCode rep S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE lift
  obtain ⟨ρ,L,hd⟩ := lift
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
  have dim := generic_curve_bound h.generic D.p ρ hd
  exact he c K rows d w k r v p q E unitCode invCode rep S h D F t U A B T hv H hq hE
    (certificate_of_curve_lift T h.generic dim ρ L)

end Positive.Whole.ConnectedCurve
