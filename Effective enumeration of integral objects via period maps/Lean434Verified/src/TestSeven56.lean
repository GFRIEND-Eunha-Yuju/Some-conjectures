import TestSeven56Failure
import TestSeven56Normal

/-! # §7. Two failures of lifting

The witnesses below are fixed throughout: `surfaceD`, `coneD` over the
same arithmetic open, `surfaceOpenJ`, `coneOpenJ` over the same complex
point, and the two *actual* maps `surfaceR`, `coneR` from smooth models.
There is no parameter supplying a period map, a discrepancy comparison,
a resolution, an arithmetic assumption or an infinite set of points. -/

noncomputable section
namespace Q478.TheoremSeven.Seven56
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry
open Q478.Branch Q478.Branch.Surface Q478.Branch.Surface.Resolution Q478.Branch.Surface.Sections
open Q478.Cone.QuotientModel Q478.Cone.QuotientModel.Resolution.ComplexCharts
open Positive Positive.PlaceInput Positive.Active Positive.Active.RelativeDiagonal Positive.PathGeneration
open Positive.Output.AtlasComparison Positive.Output.StackTransport Positive.Whole.Seven44
open Seven53 Seven54 Seven55 Cone55
open scoped Classical TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 650000
set_option synthInstance.maxSize 6500
open Q478.Twelve.LegendreProduct
open PolarizedOrbit (integralSp)
open Positive.TheoremSix
open Filter Topology OAI.NumberTheory.Transcendence.Analytic
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Divisorial
open Q478.Branch.Surface.Crossing Positive.Output.AtlasYoneda
universe u v w

set_option backward.isDefEq.respectTransparency true

/-- All field fibres are tested, not only the generic fibre.  Every complex
base point yields the same pullback squares on the two named atlases. -/
structure ArithmeticExamples : Prop where
  ring : IsLocalization.Away (6 : ℤ) Ground
  total :
    (IsAffine surfaceD.U ∧ IsIntegral surfaceD.U ∧ ¬ nnNormal surfaceD.U) ∧
    (IsAffine coneD.U ∧ IsIntegral coneD.U ∧ nnNormal coneD.U)
  flat :
    (Flat surfaceP ∧ Surjective surfaceP ∧ LocallyOfFinitePresentation surfaceP) ∧
    (Flat coneP ∧ Surjective coneP ∧ LocallyOfFinitePresentation coneP)
  fibres (K : Type) [Field K] (i : Ground →+* K) :
    (IsIntegral (pullback (Sp.map i) surfaceProjection) ∧
      ¬ nnNormal (pullback (Sp.map i) surfaceProjection) ∧
      topologicalKrullDim ↥(pullback (Sp.map i) surfaceProjection : Scheme.{0}) = 2) ∧
    (IsIntegral (pullback (Sp.map i) coneProjection) ∧
      nnNormal (pullback (Sp.map i) coneProjection) ∧
      topologicalKrullDim ↥(pullback (Sp.map i) coneProjection : Scheme.{0}) = 3)
  overPlaces (K : Type) [Field K] [Algebra Ground K] :
    let b : Sp K ⟶ Seven55.base := Spec.algebraMap Ground K ≫ baseIso.hom
    (IsIntegral (pullback b surfaceP) ∧ topologicalKrullDim ↥(pullback b surfaceP : Scheme.{0}) = 2 ∧
      ¬ IsIntegrallyClosed (XRing K)) ∧
    (IsIntegral (pullback b coneP) ∧ topologicalKrullDim ↥(pullback b coneP : Scheme.{0}) = 3 ∧
      IsIntegrallyClosed (K ⊗[Ground] QuotientRing))
  extending :
    {p : Sp ℚ ⟶ XSpec Ground | p ≫ pX Ground = Spec.algebraMap Ground ℚ ∧
      ∃ e : Sp Ground ⟶ XSpec Ground, e ≫ pX Ground = 𝟙 _ ∧
        Spec.algebraMap Ground ℚ ≫ e = p}.Infinite ∧
    {p : Sp ℚ ⟶ Sp QuotientRing | p ≫ Spec.algebraMap Ground QuotientRing =
      Spec.algebraMap Ground ℚ ∧ ∃ e : Sp Ground ⟶ Sp QuotientRing,
        e ≫ Spec.algebraMap Ground QuotientRing = 𝟙 _ ∧ Spec.algebraMap Ground ℚ ≫ e = p}.Infinite
  complexPoint (b : Sp ℂ ⟶ Sp Ground) :
    b = Spec.algebraMap Ground ℂ ∧ b ≫ baseIso.hom = atComplex
  sections (u : Groundˣ) :
    ((unitSection u ≫ conductor) ≫ surfaceProjection = 𝟙 _ ∧
      Spec.algebraMap Ground ℚ ≫ unitSection u ≫ conductor = surfaceAt u ∧
      (surfaceUnit u).val.hom ≫ uMap surfaceD atComplex = Spec.algebraMap ℚ ℂ ≫ surfaceAt u) ∧
    ((unitSection u ≫ vertex) ≫ coneProjection = 𝟙 _ ∧
      Spec.algebraMap Ground ℚ ≫ unitSection u ≫ vertex = PeriodJoint.genericAt u ∧
      (coneUnit u).val.hom ≫ uMap coneD atComplex = Spec.algebraMap ℚ ℂ ≫ PeriodJoint.genericAt u)
  squares (b : Sp ℂ ⟶ Sp Ground) :
    IsPullback surfaceOpenJ.obj.π (uMap surfaceD atComplex) b surfaceProjection ∧
    IsPullback coneOpenJ.obj.π (uMap coneD atComplex) b coneProjection
  sequence : Function.Injective (fun n ↦ surfaceAt (PeriodJoint.power n)) ∧
    Function.Injective (fun n ↦ PeriodJoint.genericAt (PeriodJoint.power n)) ∧
    ∀ n, PeriodJoint.value (PeriodJoint.power n) = 2^(n+1)
  quarter : PeriodJoint.value PeriodJoint.quarterUnit = 1/4

set_option backward.isDefEq.respectTransparency false

/-- Both the Siegel quotient and its weight-one orbit description.  The
composite in each assertion involves the analytification of the very
morphism whose properness and birationality are asserted here. -/
structure PeriodExamples : Prop where
  sharp :
    (PresentedInfinite surfaceP presentation.generic ∧ SevenPeriod surfaceOpenJ ∧
      AlgebraicGeometry.IsReduced (R₀ surfaceD atComplex).U ∧
      ¬ nnNormal (R₀ surfaceD atComplex).U ∧ topologicalKrullDim (R₀ surfaceD atComplex).U = 2) ∧
    (PresentedInfinite coneP presentation.generic ∧ SevenPeriod coneOpenJ ∧
      nnNormal (R₀ coneD atComplex).U ∧ topologicalKrullDim (R₀ coneD atComplex).U = 3)
  integral : IsIntegral (R₀ surfaceD atComplex).U ∧ IsIntegral (R₀ coneD atComplex).U
  resolutions :
    (IsIntegral (Resolution.YSpec ℂ) ∧ Smooth (pY ℂ) ∧ IsFinite surfaceR ∧ IsProper surfaceR ∧
      Surjective surfaceR ∧ Scheme.BirationalOver surfaceR (𝟙 _)) ∧
    (IsIntegral Index.Y ∧ Smooth (Glue.blowdown ≫ πX) ∧ IsProper coneR ∧
      Surjective coneR ∧ Scheme.BirationalOver coneR (𝟙 _))
  surfaceOver : surfaceR ≫ surfaceOpenJ.obj.π = pY ℂ
  coneOver : coneR ≫ coneOpenJ.obj.π = Glue.blowdown ≫ πX
  identification :
    surfaceR.an surfaceR_over = surfaceResolved ∧ coneR.an coneR_over = coneResolved
  original :
    ((∀ c, (openSurfacePure ⁻¹' {c}).Finite) ∧
      ∀ u, openSurfacePure (surfaceOpenJ.source u) = openSurfacePure (surfaceOpenJ.target u)) ∧
    ((∀ c, (openConePure ⁻¹' {c}).Finite) ∧
      ∀ u, openConePure (coneOpenJ.source u) = openConePure (coneOpenJ.target u))
  resolved :
    (Pure.AfterResolution (ρ := pY ℂ) (s := Sp.pt (RingHom.id ℂ))
      (weightOne 2) (complexify 2) (integralSp 2) (integral_isometric 2)
      (openSurfacePure ∘ surfaceR.an surfaceR_over) ∧
      ∀ c, ((openSurfacePure ∘ surfaceR.an surfaceR_over) ⁻¹' {c}).Finite) ∧
    (Pure.AfterResolution (ρ := Glue.blowdown ≫ πX) (s := Sp.pt (RingHom.id ℂ))
      (weightOne 3) (complexify 3) (integralSp 3) (integral_isometric 3)
      (openConePure ∘ coneR.an coneR_over) ∧
      ¬ ((openConePure ∘ coneR.an coneR_over) ⁻¹'
        {siegelOrbit 3 (PeriodJoint.siegel ComplexFibre.branchPoint)}).Countable)
  loci :
    (∀ x : surfaceOpenJ.obj.ratPt, (∃ b : surfaceOpenJ.obj.ratPt → PureDomain 2,
      HolAt b x ∧ ∀ᶠ t in 𝓝 x, b t ∈ openSurfacePure t) ↔ x ≠ surfaceBranch) ∧
    (∀ x : coneOpenJ.obj.ratPt, (∃ b : coneOpenJ.obj.ratPt → PureDomain 3,
      HolAt b x ∧ ∀ᶠ t in 𝓝 x, b t ∈ openConePure t) ↔ x ≠ coneBranch)
  specialValues (u : Groundˣ) :
    openSurfacePure (surfaceUnit u) = siegelOrbit 2 (Joint.siegel (sx u)) ∧
    openConePure (coneUnit u) = siegelOrbit 3 (PeriodJoint.siegel (cx u))
  distinct :
    Function.Injective (fun n ↦ openSurfacePure (surfaceUnit (PeriodJoint.power n))) ∧
    Function.Injective (fun n ↦ openConePure (coneUnit (PeriodJoint.power n)))
  atUnits (u : Groundˣ) :
    ((∃ b : surfaceOpenJ.obj.ratPt → PureDomain 2,
       HolAt b (surfaceUnit u) ∧ ∀ᶠ t in 𝓝 (surfaceUnit u), b t ∈ openSurfacePure t) ↔
        PeriodJoint.value u ≠ 1/4) ∧
    ((∃ b : coneOpenJ.obj.ratPt → PureDomain 3,
       HolAt b (coneUnit u) ∧ ∀ᶠ t in 𝓝 (coneUnit u), b t ∈ openConePure t) ↔
        PeriodJoint.value u ≠ 1/4)
  curves (u : Groundˣ) :
    topologicalKrullDim (coneR.fiber (coneUnit u).val.support) = 1 ∧
    ¬ ((openConePure ∘ coneR.an coneR_over) ⁻¹' {openConePure (coneUnit u)}).Countable
  contraction (c : Set (PureDomain 3)) :
    (¬ ((openConePure ∘ coneR.an coneR_over) ⁻¹' {c}).Countable) ↔
      ∃ x : coneOpenJ.obj.ratPt, openConePure x = c ∧ topologicalKrullDim (coneR.fiber x.val.support) = 1
  refinements :
    (∃ (U : Scheme.{0}) (i : U ⟶ surfaceOpenJ.reduced.obj.X), IsOpenImmersion i ∧ DenseRange i ∧
      ∃ (M : Resolution.Model (i ≫ surfaceOpenJ.reduced.obj.π))
        (r : M.Y ⟶ surfaceOpenJ.reduced.obj.X) (hr : M.Resolves i surfaceOpenJ.reduced.obj.π r)
        (a : M.Y ⟶ Resolution.YSpec ℂ) (ha : a ≫ pY ℂ = M.π),
        surfaceOpenJ.objPoints ∘ r.an hr.over = surfaceR.an surfaceR_over ∘ a.an ha ∧
        Pure.AfterResolution (weightOne 2) (complexify 2) (integralSp 2) (integral_isometric 2)
          ((openSurfacePure ∘ surfaceOpenJ.objPoints) ∘ r.an hr.over)) ∧
    (∃ (U : Scheme.{0}) (i : U ⟶ coneOpenJ.reduced.obj.X), IsOpenImmersion i ∧ DenseRange i ∧
      ∃ (M : Resolution.Model (i ≫ coneOpenJ.reduced.obj.π))
        (r : M.Y ⟶ coneOpenJ.reduced.obj.X) (hr : M.Resolves i coneOpenJ.reduced.obj.π r)
        (a : M.Y ⟶ Index.Y) (ha : a ≫ Glue.blowdown ≫ πX = M.π),
        coneOpenJ.objPoints ∘ r.an hr.over = coneR.an coneR_over ∘ a.an ha ∧
        Pure.AfterResolution (weightOne 3) (complexify 3) (integralSp 3) (integral_isometric 3)
          ((openConePure ∘ coneOpenJ.objPoints) ∘ r.an hr.over))
  failures : FailedLift surfaceOpenJ ∧ FailedLift coneOpenJ
  siegel : PeriodMap (surfaceR.an surfaceR_over) newSurfaceMap surfaceBranch ∧
    PeriodMap (coneR.an coneR_over) newConeMap coneBranch
  composite : ∀ q, {y | newSurfaceMap (surfaceR.an surfaceR_over y) = q}.Finite
  obstruction :
    (¬ ∃ b : surfaceOpenJ.obj.ratPt → PureDomain 2,
      HolAt b (surfaceUnit PeriodJoint.quarterUnit) ∧
      ∀ᶠ t in 𝓝 (surfaceUnit PeriodJoint.quarterUnit), b t ∈ openSurfacePure t) ∧
    (¬ ∃ b : coneOpenJ.obj.ratPt → PureDomain 3,
      HolAt b (coneUnit PeriodJoint.quarterUnit) ∧
      ∀ᶠ t in 𝓝 (coneUnit PeriodJoint.quarterUnit), b t ∈ openConePure t)

/-- Zero boundary on the complex threefold.  The strict test on smooth
models uses the OAI pullback; its failure is also detected on one fixed
prime of the same resolution, for every choice of nonzero form. -/
structure ConeSingularities : Prop where
  lcNotKlt :
    ∃ K : WeilDivisor placeVariety.scheme,
    ∃ hQ : IsQCartier placeVariety.scheme (rationalize placeVariety.scheme K + 0),
    IsLogCanonical placeVariety place_normal 3 placeForm K 0 hQ ∧
    ¬ ∀ Y : BirationalModel placeVariety, Smooth Y.variety.structural →
      ∃ KY : WeilDivisor Y.variety.scheme,
        IsDivisorOfForm Y.variety 3 (fieldPullback Y.fieldEquiv 3 placeForm) KY ∧
        ∀ E : PrimeDivisor Y.variety.scheme, (-1 : ℚ) < (KY E : ℚ) -
          pullbackQCartier place_normal Y.morphism (rationalize placeVariety.scheme K + 0) hQ E
  model : resolvedCone.morphism = coneR ∧
    resolvedCone.variety.structural = Glue.blowdown ≫ πX ∧
    Smooth resolvedCone.variety.structural ∧
    resolvedCone.morphism exceptionalPrime.1 = coneChart.hom (Index.f Exceptional.η) ∧
    Order.coheight (resolvedCone.morphism exceptionalPrime.1) = 2
  forms (ω : RationalTopForms placeVariety 3) (hω : ω ≠ 0) :
    (∃ (K : WeilDivisor placeVariety.scheme)
        (hQ : IsQCartier placeVariety.scheme (rationalize placeVariety.scheme K + 0)),
        IsLogCanonical placeVariety place_normal 3 ω K 0 hQ) ∧
    ∀ (K : WeilDivisor placeVariety.scheme), IsDivisorOfForm placeVariety 3 ω K →
      ∀ hQ : IsQCartier placeVariety.scheme (rationalize placeVariety.scheme K + 0),
        IsLogCanonical placeVariety place_normal 3 ω K 0 hQ ∧
        (∃ KY, IsDivisorOfForm resolvedCone.variety 3 (fieldPullback resolvedCone.fieldEquiv 3 ω) KY) ∧
        ∀ KY : WeilDivisor resolvedCone.variety.scheme,
          IsDivisorOfForm resolvedCone.variety 3 (fieldPullback resolvedCone.fieldEquiv 3 ω) KY →
          (KY exceptionalPrime : ℚ) - pullbackQCartier place_normal resolvedCone.morphism
            (rationalize placeVariety.scheme K + 0) hQ exceptionalPrime = -1
  notStrict :
    ¬ ∃ (ω : RationalTopForms placeVariety 3) (K : WeilDivisor placeVariety.scheme)
      (hQ : IsQCartier placeVariety.scheme (rationalize placeVariety.scheme K + 0))
      (KY : WeilDivisor resolvedCone.variety.scheme), IsDivisorOfForm placeVariety 3 ω K ∧
      IsDivisorOfForm resolvedCone.variety 3 (fieldPullback resolvedCone.fieldEquiv 3 ω) KY ∧
      ∀ E : PrimeDivisor resolvedCone.variety.scheme, (-1 : ℚ) < (KY E : ℚ) -
        pullbackQCartier place_normal resolvedCone.morphism (rationalize placeVariety.scheme K + 0) hQ E
  branch :
    ¬ IsRegularLocalRing (placeX.Os coneBranch.val.support) ∧
    Order.coheight coneBranch.val.support = 3 ∧
    Order.coheight (coneChart.hom (Index.f Exceptional.η)) = 2
  singular (x : placeX) :
    (¬ IsRegularLocalRing (placeX.Os x) ↔ topologicalKrullDim (coneR.fiber x) = 1) ∧
    (IsRegularLocalRing (placeX.Os x) → topologicalKrullDim (coneR.fiber x) = 0)
  strict (x : placeX) :
    (¬ ∃ (ω : RationalTopForms placeVariety 3) (K : WeilDivisor placeVariety.scheme)
        (hQ : IsQCartier placeVariety.scheme (rationalize placeVariety.scheme K + 0)),
      IsDivisorOfForm placeVariety 3 ω K ∧
      ∀ Y : BirationalModel placeVariety, Smooth Y.variety.structural →
        ∀ KY : WeilDivisor Y.variety.scheme,
          IsDivisorOfForm Y.variety 3 (fieldPullback Y.fieldEquiv 3 ω) KY →
          ∀ E : PrimeDivisor Y.variety.scheme, Y.morphism E.1 ⤳ x →
            (-1 : ℚ) < (KY E : ℚ) - pullbackQCartier place_normal Y.morphism
              (rationalize placeVariety.scheme K + 0) hQ E) ↔ topologicalKrullDim (coneR.fiber x) = 1
  comparison (x : placeX) {ω : RationalTopForms atlasVariety 3}
    {K : WeilDivisor atlasVariety.scheme} (hK : IsDivisorOfForm atlasVariety 3 ω K)
    (hQ : IsQCartier atlasVariety.scheme (rationalize atlasVariety.scheme K + 0)) :
    (¬ ∀ Y : BirationalModel atlasVariety, Smooth Y.variety.structural →
      ∀ KY : WeilDivisor Y.variety.scheme,
        IsDivisorOfForm Y.variety 3 (fieldPullback Y.fieldEquiv 3 ω) KY →
        ∀ E : PrimeDivisor Y.variety.scheme, Y.morphism E.1 ⤳ coneCompare.inv x →
          (-1 : ℚ) < (KY E : ℚ) - pullbackQCartier atlas_normal Y.morphism
            (rationalize atlasVariety.scheme K + 0) hQ E) ↔ topologicalKrullDim (coneR.fiber x) = 1
  dimension :
    topologicalKrullDim {x : placeX // ¬ ∃ (ω : RationalTopForms placeVariety 3)
        (K : WeilDivisor placeVariety.scheme)
        (hQ : IsQCartier placeVariety.scheme (rationalize placeVariety.scheme K + 0)),
      IsDivisorOfForm placeVariety 3 ω K ∧
      ∀ Y : BirationalModel placeVariety, Smooth Y.variety.structural →
        ∀ KY : WeilDivisor Y.variety.scheme,
          IsDivisorOfForm Y.variety 3 (fieldPullback Y.fieldEquiv 3 ω) KY →
          ∀ E : PrimeDivisor Y.variety.scheme, Y.morphism E.1 ⤳ x →
            (-1 : ℚ) < (KY E : ℚ) - pullbackQCartier place_normal Y.morphism
              (rationalize placeVariety.scheme K + 0) hQ E} = 1

/-- Theorem 7.1 with its explicit common torus, arithmetic and analytic
conclusions, and the equality case of log canonicity. -/
structure TheoremSevenOne : Prop where
  construction : JointNormal
  arithmetic : ArithmeticExamples
  periods : PeriodExamples
  cone : ConeSingularities

theorem theorem_7_1_complete : TheoremSevenOne where
  construction := theorem_7_1_joint_normal
  arithmetic := {
    ring := sixth_away
    total := total_spaces
    flat := arithmetic_morphisms
    fibres := all_fibres
    overPlaces := relative_dimensions
    extending := infinite_extending_sections
    complexPoint := every_complex_fibre
    sections := common_sections
    squares := fun b ↦ by rw [(every_complex_fibre b).1]; exact original_squares
    sequence := ⟨theorem_7_1_joint_normal.powers.1, theorem_7_1_joint_normal.powers.2.1,
      fun n ↦ (theorem_7_1_joint_normal.powers.2.2 n).1⟩
    quarter := PeriodJoint.quarter_value }
  periods := {
    sharp := sharp_examples
    integral := integral_fibres
    resolutions := actual_resolutions
    surfaceOver := surfaceR_over
    coneOver := coneR_over
    identification := same_analytic_arrows
    original := open_pure_maps
    resolved := lift_and_fibres
    loci := open_pure_loci
    specialValues := periods_at_units
    distinct := distinct_periods
    atUnits := unit_lifting
    curves := unit_curves
    contraction := contracted
    refinements := same_refinements
    failures := failure_examples
    siegel := by
      rw [same_analytic_arrows.1, same_analytic_arrows.2]
      exact open_period_maps
    composite := fun q ↦ (lift_and_fibres.1.2 (siegelOrbit 2 q)).subset (by
      intro y hy
      exact congrArg (siegelOrbit 2) (show newSurfaceMap (surfaceR.an surfaceR_over y) = q from hy))
    obstruction := ⟨fun h ↦ (unit_lifting _).1.mp h PeriodJoint.quarter_value,
      fun h ↦ (unit_lifting _).2.mp h PeriodJoint.quarter_value⟩ }
  cone := {
    lcNotKlt := place_lc_not_klt
    model := exceptional_model
    forms := all_forms
    notStrict := no_strict_on_resolution
    branch := place_branch
    singular := curve_fibres
    strict := strict_iff_curve
    comparison := compare_strict
    dimension := place_non_klt_curve }

/-- The whole conclusion of §7.  The lower bounds retain the full stack
and embedding quantifiers.  Both minima include actual upper
witnesses, also when a failed germ of that very map is required.
The last implication concerns any proper map over an algebraically closed
field; no finite or quasi-finite morphism is assumed. -/
theorem section_seven :
    TheoremSevenOne ∧ ReducedLowerBound.{u,v} ∧ NormalLowerBound.{u,v} ∧
    (IsLeast {d | Realized.{0,0} AlgebraicGeometry.IsReduced d} 2 ∧
     IsLeast {d | Realized.{0,0} nnNormal d} 3) ∧
    (IsLeast {d | FailureDimension.{0,0} AlgebraicGeometry.IsReduced d} 2 ∧
     IsLeast {d | FailureDimension.{0,0} nnNormal d} 3) ∧
    ∀ {k : Type} [Field k] [IsAlgClosed k] {X Y : SchFT k}
      (f : Y ⟶ X) [IsProper f.hom] {T : Type w} (period : X.ratPt → T),
      (∀ t, {y : Y.ratPt | period (f.pt y) = t}.Finite) →
      IsFinite f.hom ∧ (AlgebraicGeometry.IsReduced Y.X → nnNormal X.X →
        Scheme.BirationalOver f.hom (𝟙 X.X) → IsIso f.hom) :=
  ⟨theorem_7_1_complete, reduced_lower_bound, normal_lower_bound, minima,
    failure_minima, @finite_resolution⟩

end Q478.TheoremSeven.Seven56
end
