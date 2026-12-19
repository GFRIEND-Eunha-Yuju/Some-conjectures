import TestNormal46Obstruction
import TestSeven44

/-! # Arithmetic surface nodes with lifts only after resolution

The normalization comes from the arithmetic node. In the negative branch
the failure is forced on every admissible chart of that normalization; the
bound in the positive branch is applied to the very same quotient. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS OAI.NumberTheory.Vojta.Geometry
open Q478.External Q478.Res Q478.Res.Glue Positive Positive.PathGeneration Positive.Active
open Positive.Whole Positive.Whole.ConnectedCurve Positive.TransportAdapter
open Positive.OrderComparison Positive.Resolved PathGeneration.LocalSystem Q478.Twelve.PeriodFrames HypothesisCut
open scoped Classical TensorProduct ENat
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000

namespace Positive.TheoremSix.Isolated.Normal46
open FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading
attribute [local instance] discreteGL discreteGL_spec NormalModification.qc SelectedFrame.Restriction.top

variable {S Z : Scheme.{0}} {D : Atlas S} [GroupoidLaws D] {R : Atlas (Sp ℂ)} {J : ComplexAtlas R}
    {U₀ : Scheme.{0}} {i : U₀ ⟶ J.reduced.obj.X} [IsOpenImmersion i]
    {L : Resolution.Model (i ≫ J.reduced.obj.π)} {r : L.Y ⟶ J.reduced.obj.X}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {W : Type} [AddCommGroup W] [Module ℝ W] {H : Data W}
    {β : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} [Countable Γ]
    {hΓ : Γ ≤ realIsometries H.Q} {period : J.obj.ratPt → Set (H.Domain β)}

/-- The original §7 period hypothesis, without strengthening it to a lift on
all of the normal base. -/
theorem seven_isolated (hp : Seven44.SevenPeriod J) (hn : nnNormal R.U)
    (hd : topologicalKrullDim R.U ≤ 2) : IsolatedAfterResolution J := by
  cases hp with
  | resolved hr hi hf ha hl => exact isolated_after_resolution (normal_reduction hn) hd hr hi hf ha hl

/-- On any chosen actual normalization. Only the node needs to be small. -/
theorem window_or_exceptional [IsAffine R.U] {a : Z ⟶ D.U} {π : Z ⟶ Sp ℂ} {b : Sp ℂ ⟶ S}
    [IsAffine Z] [LocallyOfFiniteType π] {A : AtlasAction D a π} (N : NormalModification A)
    (e : π ≫ b = a ≫ D.p) [IsClosedImmersion (pullback.lift π a e)]
    (P : RelativeScalarAtlas D b J) (pos : 0 < topologicalKrullDim Z) (hd : topologicalKrullDim Z ≤ 2)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
    (hf : ∀ d, (period ⁻¹' {d}).Finite) (ha : ∀ z, period (J.source z) = period (J.target z))
    (hl : Pure.AfterResolution H β Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over)) :
    ComplexWindow N.action (N.O.ι.fromNormalization ⁻¹ᵁ N.O) ∨
      (topologicalKrullDim Z = 2 ∧ Nonempty (N.IsolatedChart e P) ∧
        ∀ C : N.IsolatedChart e P, Exceptional hΓ period C.immersed) := by
  refine or_iff_not_imp_left.mpr fun no ↦ ?_
  let := H.flagAction β Γ hΓ
  let := finiteDimensional_real β
  have := N.finite
  have bound (C : N.IsolatedChart e P) : topologicalKrullDim C.immersed.R.U ≤ topologicalKrullDim Z :=
    C.C.e.hom.dim_le_of_locallyQuasiFinite.trans N.O.ι.fromNormalization.dim_le_of_locallyQuasiFinite
  have fail (C : N.IsolatedChart e P) : Exceptional hΓ period C.immersed := by
    apply (quotient_or_exceptional dim hr hi hf ha hl C.immersed ((bound C).trans hd)).resolve_left
    rintro ⟨K,F,u,target⟩
    exact no (window_of_quotient N e C.C C.Q u target)
  obtain ⟨C⟩ := N.exists_isolatedChart e P pos
  exact ⟨le_antisymm hd ((fail C).1.ge.trans (bound C)),⟨C⟩,fail⟩

section Arithmetic
open NumberField ZeroJoin
variable [IsAffineHom D.p] [LocallyOfFiniteType D.p] [QuasiCompact D.t] [QuasiSeparated D.t]
  {K : IntermediateField ℚ ℂ} [NumberField K] {b : Sp K ⟶ S}

/-- The arithmetic alternative for a *particular* node. Neither an initial
arithmetic cover nor an assumption about exceptional loops is required. -/
theorem normalized_or_exceptional [IsAffine R.U] (ρ : K →+* ℂ)
    (P : RelativeScalarAtlas D (Sp.map ρ ≫ b) J)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
    (hf : ∀ d, (period ⁻¹' {d}).Finite) (ha : ∀ w, period (J.source w) = period (J.target w))
    (hl : Pure.AfterResolution H β Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
    {z : Z ⟶ Sp K} {α : Z ⟶ D.U} (e : z ≫ b = α ≫ D.p)
    [IsClosedImmersion (pullback.lift z α e)] [AlgebraicGeometry.IsReduced Z]
    (pos : 0 < topologicalKrullDim Z) (hd : topologicalKrullDim Z ≤ 2) (hs : NodeSaturated D α z) :
    HasNormalizedCertificate D α z ∨
      (topologicalKrullDim Z = 2 ∧ ∃ Q : ImmersedPatch J, Exceptional hΓ period Q) := by
  refine or_iff_not_imp_right.mpr fun no ↦ normalized_of_window e hs ?_
  intro haZ hftZ A M hm
  let v := pullback.fst z (Sp.map ρ)
  let y := pullback.snd z (Sp.map ρ)
  have sq := IsPullback.of_hasPullback z (Sp.map ρ)
  obtain ⟨hy,ht,_⟩ := node_affine_finiteType_baseChange e sq
  have := node_isReduced_baseChange e sq
  have ec : y ≫ Sp.map ρ ≫ b = (v ≫ α) ≫ D.p := by
    rw [← Category.assoc,← sq.w,Category.assoc,e,Category.assoc]
  have := node_relative_closed_baseChange e sq ec
  have := mono_prod_lift_of_relative_closed ec
  obtain ⟨N,hN⟩ := (A.baseChange sq).normal_modification
  apply M.complex_of_place sq N hm hN
  apply (window_or_exceptional N ec P (positive_field_pullback sq pos)
    ((field_pullback_dim_le sq).trans hd) dim hr hi hf ha hl).resolve_right
  rintro ⟨de,⟨C⟩,fail⟩
  exact no ⟨le_antisymm hd (de.ge.trans (field_pullback_dim_le sq)),C.immersed,fail C⟩

/-- Specialization to the object scheme used in the arithmetic input.
The failed node, if present, is a reduced saturated surface over `K`. -/
theorem certificates_or_exceptional (ρ : K →+* ℂ)
    (hn : nnNormal J.reduced.obj.X) (hd : topologicalKrullDim R.U ≤ 2)
    [IsAffine R.U] (P : RelativeScalarAtlas D (Sp.map ρ ≫ b) J)
    (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
    (hf : ∀ d, (period ⁻¹' {d}).Finite) (ha : ∀ w, period (J.source w) = period (J.target w))
    (hl : Pure.AfterResolution H β Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over)) :
    CertificateCondition D b ∨
      ∃ (Y : Scheme.{0}) (z : Y ⟶ Sp K) (α : Y ⟶ D.U) (e : z ≫ b = α ≫ D.p),
        IsClosedImmersion (pullback.lift z α e) ∧ AlgebraicGeometry.IsReduced Y ∧ NodeSaturated D α z ∧
        topologicalKrullDim Y = 2 ∧ ¬ HasAtlasCertificate D α z ∧
        ∃ Q : ImmersedPatch J, Exceptional hΓ period Q := by
  refine or_iff_not_imp_right.mpr fun no ↦ ?_
  intro Y z α e hc hred pos hs
  by_contra fail
  have bound : topologicalKrullDim (pullback (Sp.map ρ ≫ b) D.p : Scheme.{0}) ≤ 2 := by
    let k := P.base.isoPullback
    exact k.inv.dim_le_of_locallyQuasiFinite.trans hd
  rcases normalized_or_exceptional ρ P (isolated J hn hd).2 hr hi hf ha hl e pos
    (node_dim_le_two_of_chart ρ bound e) hs with ok | ⟨de,bad⟩
  · exact fail ok.forget
  · exact no ⟨Y,z,α,e,hc,hred,hs,de,fail,bad⟩
end Arithmetic

#print axioms seven_isolated
#print axioms window_or_exceptional
#print axioms normalized_or_exceptional
#print axioms certificates_or_exceptional
end Positive.TheoremSix.Isolated.Normal46
end
