import TestSeven56Units
import TestSeven56Min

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
open Positive.Output Positive.Output.AtlasYoneda PlaceRaw PlaceDecode PlaceDecodeSearch
open PlaceCodes PlacePresentation PlaceCount PlaceNormalize PlaceSyntax PlaceDeep
open FlagIsometry PeriodDomainInput
open private pull_horizontal from TestSeven54Atlas
universe u v

/-! The obstruction and the projective-resolution lift are about the same
period function, not two independently quantified maps on the same atlas. -/

/-- The actual point maps of the projective resolutions factor through
`surfaceR` and `coneR`.  The lifts here are asserted for the fixed original
functions, not merely for some witness to `SevenPeriod`. -/
theorem same_refinements :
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
          ((openConePure ∘ coneOpenJ.objPoints) ∘ r.an hr.over)) := by
  constructor
  · let h := Fibre.complex_resolution
    have := h.integralSource
    have := h.integralTarget
    have := h.proper
    have := h.surjective
    have := h.iso
    have := actual_resolutions.1.2.1
    obtain ⟨U,i,hi,hd,M,r,hr,a,ha,comm⟩ := atlas_refinement (J := surfaceOpenJ)
      (f := pX ℂ) (ρ := pY ℂ) surfaceChart surface_chart_over (π ℂ) h.over (isoOpen ℂ) h.denseSource
    refine ⟨U,i,hi,hd,M,r,hr,a,ha,?_,?_⟩
    · rw [same_analytic_arrows.1]; exact comm
    · refine after_resolution (f := (newSurfaceMap ∘ surfaceOpenJ.objPoints) ∘ r.an hr.over) ?_
      intro y
      rw [Function.comp_assoc, comm, ← Function.comp_assoc]
      exact pull_horizontal (open_period_maps.1.resolved _) (a.regAt_an ha y)
  · have := Singularity.fibre_integral
    have := Glue.proper_blowdown
    have := Glue.surjective_blowdown
    have := Glue.isIso_away
    have := actual_resolutions.2.2.1
    have := actual_resolutions.2.1
    obtain ⟨U,i,hi,hd,M,r,hr,a,ha,comm⟩ := atlas_refinement (J := coneOpenJ)
      (f := πX) (ρ := Glue.blowdown ≫ πX) coneChart cone_chart_over Glue.blowdown rfl Glue.away
      Glue.dense_preimage_away
    refine ⟨U,i,hi,hd,M,r,hr,a,ha,?_,?_⟩
    · rw [same_analytic_arrows.2]; exact comm
    · refine after_resolution (f := (newConeMap ∘ coneOpenJ.objPoints) ∘ r.an hr.over) ?_
      intro y
      rw [Function.comp_assoc, comm, ← Function.comp_assoc]
      exact pull_horizontal (open_period_maps.2.resolved _) (a.regAt_an ha y)

/-- Quantify over arbitrary polarized data, not just the two Siegel spaces.
A failed germ is tested directly on the orbit-valued function being lifted. -/
inductive FailedLift {R : Atlas (Sp ℂ)} (J : ComplexAtlas R) : Prop where
  | atPoint {U : Scheme.{0}} {i : U ⟶ J.reduced.obj.X} [IsOpenImmersion i]
      {M : Resolution.Model (i ≫ J.reduced.obj.π)} {r : M.Y ⟶ J.reduced.obj.X}
      {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
      {W : Type} [AddCommGroup W] [Module ℝ W] {H : Data W}
      {β : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} [Countable Γ]
      {hΓ : Γ ≤ realIsometries H.Q} {period : J.obj.ratPt → Set (H.Domain β)}
      (hr : M.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
      (hf : ∀ c, (period ⁻¹' {c}).Finite)
      (ha : ∀ u, period (J.source u) = period (J.target u))
      (hl : Pure.AfterResolution H β Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
      (x : J.obj.ratPt) (hx : ¬ ∃ b : J.obj.ratPt → H.Domain β,
        HolAt b x ∧ ∀ᶠ t in 𝓝 x, b t ∈ period t)

theorem failure_examples : FailedLift surfaceOpenJ ∧ FailedLift coneOpenJ := by
  obtain ⟨⟨_,_,_,hs,_,_,rs,_,_,_,ls⟩,⟨_,_,_,hc,_,_,rc,_,_,_,lc⟩⟩ := same_refinements
  obtain ⟨fs,fc⟩ := unit_lifting PeriodJoint.quarterUnit
  exact ⟨.atPoint (period := openSurfacePure) rs hs open_pure_maps.1.1 open_pure_maps.1.2 ls
      (surfaceUnit PeriodJoint.quarterUnit) (fun h ↦ fs.mp h PeriodJoint.quarter_value),
    .atPoint (period := openConePure) rc hc open_pure_maps.2.1 open_pure_maps.2.2 lc
      (coneUnit PeriodJoint.quarterUnit) (fun h ↦ fc.mp h PeriodJoint.quarter_value)⟩

/-- The dimensions with an actual failure, in the same arithmetic category as `Realized`. -/
inductive FailureDimension (P : Scheme.{0} → Prop) : WithBot ℕ∞ → Prop where
  | atPlace (K : IntermediateField ℚ ℂ) [NumberField K] (rows : List (List (𝓞 K)))
      (S : Finset (FinPlace K)) (h : Presents S rows)
      (D : Atlas (placeOpen K (products rows)).toScheme) [GroupoidLaws D]
      [IsAffine D.U] [LocallyOfFiniteType D.p]
      (F : Positive.Output.AtlasComparison.Target.{v,u} (placeOpen K (products rows)).toScheme)
      [F.IsStack (Scheme.etaleTopology.over (placeOpen K (products rows)).toScheme)]
      [∀ X : Over (placeOpen K (products rows)).toScheme, IsGroupoid (Value F X)]
      (t : Tests F D) (ρ : K →+* ℂ)
      (hp : P (R₀ D (Sp.map ρ ≫ h.generic)).U)
      (hperiod : letI := affine_sft D (Sp.map ρ ≫ h.generic)
        FailedLift (J₀ D (Sp.map ρ ≫ h.generic)))
      (hi : Infinite (Skeleton (restrictStack F h.generic).EssImageSubcategory)) :
      FailureDimension P (topologicalKrullDim (R₀ D (Sp.map ρ ≫ h.generic)).U)

theorem failure_minima :
    IsLeast {d | FailureDimension.{0,0} AlgebraicGeometry.IsReduced d} 2 ∧
    IsLeast {d | FailureDimension.{0,0} nnNormal d} 3 := by
  have sub (P : Scheme.{0} → Prop) (d : WithBot ℕ∞) (h : FailureDimension.{0,0} P d) :
      Realized.{0,0} P d := by
    cases h with
    | atPlace K rows S h D F t ρ hp bad hi =>
      let := affine_sft D (Sp.map ρ ≫ h.generic)
      refine .atPlace K rows S h D F t ρ hp ?_ hi
      cases bad with
      | atPoint hr hd hf ha hl _ _ => exact .resolved hr hd hf ha hl
  refine ⟨⟨?_,fun d h ↦ minima.1.2 (sub _ d h)⟩,?_,fun d h ↦ minima.2.2 (sub _ d h)⟩
  · rw [← sharp_examples.1.2.2.2.2]
    exact FailureDimension.atPlace K₀ rows excluded presentation surfaceD (points surfaceP)
      (identityTests surfaceP) embedding sharp_examples.1.2.2.1 failure_examples.1 surface_classes
  · rw [← sharp_examples.2.2.2.2]
    exact FailureDimension.atPlace K₀ rows excluded presentation coneD (points coneP)
      (identityTests coneP) embedding sharp_examples.2.2.2.1 failure_examples.2 cone_classes

end Q478.TheoremSeven.Seven56
end
