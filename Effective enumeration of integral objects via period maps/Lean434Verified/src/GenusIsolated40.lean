import GenusAfterResolution40
import GenusResidual40

/-! Isolated singularities in arbitrary ambient dimension: the after-resolution argument on every curve node, and on charts with residual curves. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.Transcendence.Arith
open Q478.External Q478.Res Q478.Res.Glue Positive.Active Positive.PathGeneration
open Positive.TheoremSix FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
universe u v

namespace Positive.Whole
section Geometry
variable {S : Scheme.{0}} {D : Atlas S} [GroupoidLaws D] [IsAffineHom D.p]
  [LocallyOfFiniteType D.p] {K : IntermediateField ℚ ℂ} [NumberField K] {b : Sp K ⟶ S}
  (ρ : K →+* ℂ) {R : Atlas (Sp ℂ)} {J : ComplexAtlas R} [IsAffine R.U]
  (P : RelativeScalarAtlas D (Sp.map ρ ≫ b) J)
  {U₀ : Scheme.{0}} {i : U₀ ⟶ J.reduced.obj.X} [IsOpenImmersion i]
  {L : Resolution.Model (i ≫ J.reduced.obj.π)} {r : L.Y ⟶ J.reduced.obj.X}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {W : Type} [AddCommGroup W] [Module ℝ W] {H : Data W}
  {β : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} {hΓ : Γ ≤ realIsometries H.Q}
  {period : J.obj.ratPt → Set (H.Domain β)} [Countable Γ]
open ConnectedCurve
attribute [local instance] NormalModification.qc

include ρ P in
/-- No ambient dimension bound. This is a statement for the original
    K-node, not merely for a component of its complex normalization. -/
theorem curve_node_of_isolated_resolution
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
    (hf : ∀ c, (period ⁻¹' {c}).Finite)
    (ha : ∀ u, period (J.source u) = period (J.target u))
    (hl : Pure.AfterResolution H β Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
    {Z : Scheme.{0}} {z : Z ⟶ Sp K} {α : Z ⟶ D.U} (e : z ≫ b = α ≫ D.p)
    [IsClosedImmersion (pullback.lift z α e)] [AlgebraicGeometry.IsReduced Z]
    [LocallyOfFiniteType z] (A : AtlasAction D α z) (M : NormalModification A)
    (hm : M.O = z.smoothLocus) (dz : topologicalKrullDim Z = 1) : M.Complex := by
  obtain ⟨haZ,_,_⟩ := node_affine_finiteType e
  let v := pullback.fst z (Sp.map ρ)
  let y := pullback.snd z (Sp.map ρ)
  have sq := IsPullback.of_hasPullback z (Sp.map ρ)
  obtain ⟨hy,ht,_⟩ := node_affine_finiteType_baseChange e sq
  have := node_isReduced_baseChange e sq
  have ec : y ≫ Sp.map ρ ≫ b = (v ≫ α) ≫ D.p := by
    rw [← Category.assoc,← sq.w,Category.assoc,e,Category.assoc]
  have := node_relative_closed_baseChange e sq ec
  obtain ⟨N,hN,win⟩ := NormalModification.curve_window_or_obstruction (A.baseChange sq) ec P
    (curve_field_pullback sq dz) hr hi dim hf ha hl
  apply M.complex_of_place sq N hm hN
  refine win.resolve_right ?_
  rintro ⟨_,Y,hI,hS,hP,d,hz,_,notLine⟩
  exact notLine (CurvePeriod.genus_zero_iso Y d hz)

include ρ P in
/-- The projections may be at a different embedding from the given lift.
    In particular no continuation over the singular locus is assumed. -/
theorem patches_of_isolated_remainder (σ : K →+* ℂ)
    (small : ResidualCurves (RelativeDiagonal.R₀ D (Sp.map σ ≫ b)))
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
    (hf : ∀ c, (period ⁻¹' {c}).Finite)
    (ha : ∀ u, period (J.source u) = period (J.target u))
    (hl : Pure.AfterResolution H β Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over)) :
    ComplexPatches D b := by
  intro Z z α e hc hz pos _ _ _ A M hm _
  by_contra bad
  exact bad (curve_node_of_isolated_resolution ρ P dim hr hi hf ha hl e A M hm
    (residual_dimensions M hm e pos bad σ small).1)

include ρ P in
theorem condition_of_isolated_remainder [QuasiCompact D.t] [QuasiSeparated D.t]
    (σ : K →+* ℂ) (small : ResidualCurves (RelativeDiagonal.R₀ D (Sp.map σ ≫ b)))
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
    (hf : ∀ c, (period ⁻¹' {c}).Finite)
    (ha : ∀ u, period (J.source u) = period (J.target u))
    (hl : Pure.AfterResolution H β Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over)) :
    CertificateCondition D b :=
  condition_of_complex (patches_of_isolated_remainder ρ P σ small dim hr hi hf ha hl)

end Geometry
end Positive.Whole
