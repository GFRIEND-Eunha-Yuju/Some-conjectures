import TestSeven56Relative
import TestSeven56Match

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

/-! From the common arithmetic curve to the two lifting tests. -/

theorem every_complex_fibre (b : Sp ℂ ⟶ Sp Ground) :
    b = Spec.algebraMap Ground ℂ ∧ b ≫ baseIso.hom = atComplex := by
  have h : b = Spec.algebraMap Ground ℂ := by
    rw [← Sp.map_pre b]
    change Sp.map _ = Sp.map (algebraMap Ground ℂ)
    apply congrArg Sp.map
    have := sixth_away
    apply IsLocalization.ringHom_ext (Submonoid.powers (6 : ℤ))
    exact RingHom.ext fun z ↦ by simp
  exact ⟨h,by rw [h,← complexPoint_eq]; exact complex_square⟩

/-- Written with both structure equations, hence genuine integral sections
and genuine rational generic points. -/
theorem common_sections (u : Groundˣ) :
    ((unitSection u ≫ conductor) ≫ surfaceProjection = 𝟙 _ ∧
      Spec.algebraMap Ground ℚ ≫ unitSection u ≫ conductor = surfaceAt u ∧
      (surfaceUnit u).val.hom ≫ uMap surfaceD atComplex = Spec.algebraMap ℚ ℂ ≫ surfaceAt u) ∧
    ((unitSection u ≫ vertex) ≫ coneProjection = 𝟙 _ ∧
      Spec.algebraMap Ground ℚ ≫ unitSection u ≫ vertex = PeriodJoint.genericAt u ∧
      (coneUnit u).val.hom ≫ uMap coneD atComplex = Spec.algebraMap ℚ ℂ ≫ PeriodJoint.genericAt u) := by
  obtain ⟨hu,hs,hc⟩ := theorem_7_1_joint_normal.sections u
  exact ⟨⟨by rw [Category.assoc,surfaceProjection,conductor_over,hu],hs,(unit_specialization u).1⟩,
    by rw [Category.assoc,coneProjection,vertex_over,hu],hc,(unit_specialization u).2⟩

theorem periods_at_units (u : Groundˣ) :
    openSurfacePure (surfaceUnit u) = siegelOrbit 2 (Joint.siegel (sx u)) ∧
    openConePure (coneUnit u) = siegelOrbit 3 (PeriodJoint.siegel (cx u)) := by
  unfold surfaceUnit coneUnit
  rw [surface_factor, cone_factor]
  exact ⟨congrArg (siegelOrbit 2) ((congrArg surfaceMap (surfaceEquiv.apply_symm_apply
      (surfaceToAtlas (sx u)))).trans (congrArg Joint.siegel (surface_roundtrip _))),
    congrArg (siegelOrbit 3) ((congrArg coneMap (coneEquiv.apply_symm_apply
      (coneToAtlas (cx u)))).trans (congrArg PeriodJoint.siegel (cone_roundtrip _)))⟩

theorem distinct_periods :
    Function.Injective (fun n ↦ openSurfacePure (surfaceUnit (PeriodJoint.power n))) ∧
    Function.Injective (fun n ↦ openConePure (coneUnit (PeriodJoint.power n))) := by
  constructor
  · intro m n h
    dsimp only at h
    rw [(periods_at_units _).1,(periods_at_units _).1] at h
    exact powers_period_injective.1 ((siegelOrbit 2).injective h)
  · intro m n h
    dsimp only at h
    rw [(periods_at_units _).2,(periods_at_units _).2] at h
    exact powers_period_injective.2 ((siegelOrbit 3).injective h)

theorem unit_lifting (u : Groundˣ) :
    ((∃ b : surfaceOpenJ.obj.ratPt → PureDomain 2,
       HolAt b (surfaceUnit u) ∧ ∀ᶠ t in 𝓝 (surfaceUnit u), b t ∈ openSurfacePure t) ↔
        PeriodJoint.value u ≠ 1/4) ∧
    ((∃ b : coneOpenJ.obj.ratPt → PureDomain 3,
       HolAt b (coneUnit u) ∧ ∀ᶠ t in 𝓝 (coneUnit u), b t ∈ openConePure t) ↔
        PeriodJoint.value u ≠ 1/4) := by
  have hs : Function.Injective (surfaceChart.hom.an (s := Sp.pt (RingHom.id ℂ)) surface_chart_over) :=
    fun _ _ h ↦ Subtype.ext (surfaceChart.hom.pt_injective (congrArg Subtype.val h))
  have hc : Function.Injective (coneChart.hom.an (s := Sp.pt (RingHom.id ℂ)) cone_chart_over) :=
    fun _ _ h ↦ Subtype.ext (coneChart.hom.pt_injective (congrArg Subtype.val h))
  rw [open_pure_loci.1,open_pure_loci.2]
  obtain ⟨as,ac⟩ := theorem_7_1_joint_normal.localLifts u
  rw [horizontal_iff,theorem_7_1_joint_normal.surfacePeriod.locus] at as
  rw [horizontal_iff,theorem_7_1_joint_normal.conePeriod.locus] at ac
  exact ⟨(not_congr hs.eq_iff).trans as,(not_congr hc.eq_iff).trans ac⟩

/-- Every integral unit sits under a contracted curve, not just the
single point at which local liftability fails. -/
theorem unit_curves (u : Groundˣ) :
    topologicalKrullDim (coneR.fiber (coneUnit u).val.support) = 1 ∧
    ¬ ((openConePure ∘ coneR.an coneR_over) ⁻¹' {openConePure (coneUnit u)}).Countable := by
  have h : ¬ IsRegularLocalRing (placeX.Os (coneUnit u).val.support) := by
    have ht := (theorem_7_1_joint_normal.exceptional u).1
    rw [show (coneUnit u).val.support = coneChart.hom (cx u).val.support from
      Scheme.pt.support_pt coneChart.hom _, regular_transport, Singularity.regular_local_iff]
    exact not_not.mpr ht
  have hd := (curve_fibres _).1.mp h
  exact ⟨hd,(contracted _).mpr ⟨_,rfl,hd⟩⟩

/-- The earlier atlas test lies on exactly the same centre, even at its
nonclosed points. No change of canonical divisor is imposed on that atlas. -/
theorem compare_strict (x : placeX) {ω : RationalTopForms atlasVariety 3}
    {K : WeilDivisor atlasVariety.scheme} (hK : IsDivisorOfForm atlasVariety 3 ω K)
    (hQ : IsQCartier atlasVariety.scheme (rationalize atlasVariety.scheme K + 0)) :
    (¬ ∀ Y : BirationalModel atlasVariety, Smooth Y.variety.structural →
      ∀ KY : WeilDivisor Y.variety.scheme,
        IsDivisorOfForm Y.variety 3 (fieldPullback Y.fieldEquiv 3 ω) KY →
        ∀ E : PrimeDivisor Y.variety.scheme, Y.morphism E.1 ⤳ coneCompare.inv x →
          (-1 : ℚ) < (KY E : ℚ) - pullbackQCartier atlas_normal Y.morphism
            (rationalize atlasVariety.scheme K + 0) hQ E) ↔ topologicalKrullDim (coneR.fiber x) = 1 :=
  (not_congr ((atlas_smooth_strict_iff hK hQ _).trans (regular_transport coneCompare.inv x))).trans
    (curve_fibres x).1

end Q478.TheoremSeven.Seven56
end
