import GenusWitness40
import GenusIsolated40

/-! When the period is lifted only after resolution we still retain the normalization for the following nodes. -/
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
variable [QuasiCompact D.t] [QuasiSeparated D.t]

include ρ P in
/-- Even if the ambient resolution is not finite, the finite modification
    for the selected arithmetic node is its actual normalization. -/
theorem isolated_normalized_node (σ : K →+* ℂ)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
    (hf : ∀ c, (period ⁻¹' {c}).Finite)
    (ha : ∀ u, period (J.source u) = period (J.target u))
    (hl : Pure.AfterResolution H β Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
    {Z : Scheme.{0}} {z : Z ⟶ Sp K} {α : Z ⟶ D.U} (e : z ≫ b = α ≫ D.p)
    [IsClosedImmersion (pullback.lift z α e)] [AlgebraicGeometry.IsReduced Z]
    (pos : 0 < topologicalKrullDim Z) (hs : NodeSaturated D α z)
    (small : topologicalKrullDim Z ≤ 1 ∨ ResidualCurves (RelativeDiagonal.R₀ D (Sp.map σ ≫ b))) :
    HasNormalizedCertificate D α z := by
  apply normalized_of_window e hs
  intro haZ hftZ C M hm
  by_contra bad
  apply bad
  apply curve_node_of_isolated_resolution ρ P dim hr hi hf ha hl e C M hm
  exact small.elim (fun d ↦ le_antisymm d ((WithBot.one_le_iff_pos _).mpr pos))
    (fun rest ↦ (residual_dimensions M hm e pos bad σ rest).1)
end Geometry
end Positive.Whole
