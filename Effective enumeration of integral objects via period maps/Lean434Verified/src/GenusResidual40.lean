import GenusNodes40

/-! The undetected part of a complex chart can now contain entire curves. -/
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

/-- No classification axiom: the effective case gives the entire maps; in the
    other case the one-point linear system realizes the projective line. -/
theorem low_curve_classification : LowCurveClassification := by
  intro Y hI hS hP dim
  by_cases he : OAI.NumberTheory.Vojta.Geometry.Eff (canonical Y.π)
  · exact Differential.lowShapes_of_effective dim he
  · have hz : hd Y.π (canonical Y.π) = 0 :=
      le_antisymm (le_of_not_gt (mt (eff_iff_hd _).mpr he)) (hd_nonneg _ _)
    obtain ⟨e⟩ := genus_zero_iso Y dim hz
    exact lowShapes_of_rational dim e

variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k) (b : Sp K ⟶ (placeOpen K s).toScheme)

include T in
/-- The period lift and the control of the undetected locus can be at
    different complex places. The ambient dimension is arbitrary. -/
theorem certificate_of_small_remainder (σ : K →+* ℂ) (small : SmallRemainder (D := D) b σ)
    (ρ : K →+* ℂ) [IsSFT (pullback.fst (Sp.map ρ ≫ b) D.p)]
    (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b))) : CertificateCondition D b :=
  condition_of_curve_shapes T b σ small (curve_shapes_of_classification T b low_curve_classification ρ L)

include T in
/-- A concrete sufficient test on closed fibres. No curves, global projections
    or choices of equations for these fibres need be supplied to the program. -/
theorem certificate_of_joint_fibres (σ : K →+* ℂ) {I : Type*}
    (p : I → Global (RelativeDiagonal.R₀ D (Sp.map σ ≫ b)))
    (fib : ∀ x, IsClosed {x} → ∃ (Y : Scheme.{0})
      (j : Y ⟶ (RelativeDiagonal.R₀ D (Sp.map σ ≫ b)).U),
      IsClosedImmersion j ∧ topologicalKrullDim Y ≤ 1 ∧ joint p x ⊆ Set.range j)
    (ρ : K →+* ℂ) [IsSFT (pullback.fst (Sp.map ρ ≫ b) D.p)]
    (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b))) : CertificateCondition D b := by
  obtain ⟨ha,hft⟩ := node_projection_of_chart T
  let : LocallyOfFiniteType (RelativeDiagonal.R₀ D (Sp.map σ ≫ b)).p :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst (Sp.map σ ≫ b) D.p))
  exact certificate_of_small_remainder T b σ (.inr (residual_of_fibres p fib)) ρ L

/-- The original uniform program works even on higher-dimensional inputs
    with only residual curves. No `Sparse`, `CurveShapes` or target promise. -/
theorem residual_lift_enumeration :
    ∃ g : PlaceRaw.Input →. Reply, Partrec g ∧ Partrec (count (answers g)) ∧
      EnumeratesWithCertificates.{u,v} g ∧
      EnumeratesWithLift.{u,v,i} g (fun {D} {_} _ => ResidualCurves D) := by
  obtain ⟨g,hg,hc,he⟩ := theorem_3_2.{u,v}
  refine ⟨g,hg,hc,he,?_⟩
  intro c K _ rows d w k r v p q E unitCode invCode rep S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE lift
  obtain ⟨ρ,L,hd⟩ := lift
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
  exact he c K rows d w k r v p q E unitCode invCode rep S h D F t U A B T hv H hq hE
    (certificate_of_small_remainder T h.generic ρ (.inr hd) ρ L)

end Positive.Whole.ConnectedCurve
