import TestComponent53Strict

/-! # Strict endpoint failure for the original frame of the failing node. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open Filter Set Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Twelve.PeriodFrames Q478.Hodge
open Q478.Res Q478.Res.Glue Q478.Hodge.PeriodTransport
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Positive.Resolved Positive.OrderComparison Positive.Active.LogPullback
open Positive.PathGeneration.LocalSystem
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] discreteGL discreteGL_spec WindowCompletion.sm
  WindowCompletion.integral WindowCompletion.proj WindowCompletion.inc
  FinitePatch.irr FinitePatch.sm FinitePatch.qp FinitePatch.smT FinitePatch.inc
open Positive.ResolutionAnalytic Positive.ResolutionGerms TopologicalSpace Positive.Whole
open scoped TensorProduct
namespace Positive.TheoremSix.Isolated.Positive51
open Normal46 FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading
local notation "s₀" => Sp.pt (RingHom.id ℂ)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {W : Type} [AddCommGroup W] [Module ℝ W] {D : Data W}
    {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} [Countable Γ]
    {hΓ : Γ ≤ realIsometries D.Q}
    {R : Atlas (Sp ℂ)} {J : ComplexAtlas R} {period : J.obj.ratPt → Set (D.Domain b)}
    {Z : Scheme.{0}} {i : Z ⟶ J.reduced.obj.X} [IsOpenImmersion i]
    {L : Resolution.Model (i ≫ J.reduced.obj.π)} {r : L.Y ⟶ J.reduced.obj.X}

open HypothesisCut
attribute [local instance] SelectedFrame.Restriction.top

open SelectedFrame.Restriction
def StrictWindow (P : ImmersedPatch J) (hΓ : Γ ≤ realIsometries D.Q)
    (period : J.obj.ratPt → Set (D.Domain b)) : Prop :=
    letI := D.flagAction b Γ hΓ
    letI := finiteDimensional_real b
    ∃ (K : ∀ x : P.patch.T.ratPt, LiftGerm (Flag (D.model b)) x)
      (F : SelectedFrame (J₀ := openComplex P.patch) Γ W K (𝟙 (openComplex P.patch).obj) (onOpen P.patch)),
      (∀ x y, y ∈ F.A x → MulAction.orbit Γ (F.q x y) =
        Subtype.val '' period (P.f.pt (P.patch.v.pt y))) ∧
      ∃ hc : PureFrameGrading.Compatible b Γ F.A F.q, ∀ u : F.Restriction,
        ¬ QuotientTarget u ∧ ∀ (Y : WindowCompletion P.patch.O)
          (start : FiniteImage (F.C.loopGroup u.b)), u.StrictFailure hc Y start

theorem WindowFailure.strict {P : ImmersedPatch J} (h : WindowFailure P hΓ period) :
    StrictWindow P hΓ period := by
  let := D.flagAction b Γ hΓ
  let := finiteDimensional_real b
  obtain ⟨K,F,eq,hc,fail⟩ := h
  exact ⟨K,F,eq,hc,fun u ↦ ⟨(fail u).1,fun Y start ↦ ((fail u).2 Y start).strict⟩⟩

#print axioms WindowFailure.strict
end Positive.TheoremSix.Isolated.Positive51
end

noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry Q478.Res Q478.Res.Glue Q478.Cover
open Positive Positive.Active Positive.Whole Positive.PathGeneration Positive.Whole.Seven44
open Positive.TheoremSix.Isolated HypothesisCut
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.Component52
open Normal46 AtlasAction.ArithmeticStage
local notation "s₀" => Sp.pt (RingHom.id ℂ)
variable {S X M Y : Scheme.{0}} {D : Atlas S} {b : Sp ℂ ⟶ S}
  {R : Atlas (Sp ℂ)} {J : ComplexAtlas R} {T O A : SchFT ℂ}
  {π : X ⟶ Sp ℂ} {a : X ⟶ D.U} {p : M ⟶ X}

open Positive.TheoremSix FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading SelectedFrame.Restriction
open scoped TensorProduct

inductive StrictPatch (P : ImmersedPatch J) : Prop where
  | resolved {U₀ : Scheme.{0}} {i : U₀ ⟶ J.reduced.obj.X} [IsOpenImmersion i]
      {L : Resolution.Model (i ≫ J.reduced.obj.π)} {r : L.Y ⟶ J.reduced.obj.X}
      {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
      {W : Type} [AddCommGroup W] [Module ℝ W] {H : Data W}
      {β : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} [Countable Γ]
      {hΓ : Γ ≤ realIsometries H.Q} {period : J.obj.ratPt → Set (H.Domain β)}
      (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
      (hf : ∀ c, (period ⁻¹' {c}).Finite)
      (ha : ∀ u, period (J.source u) = period (J.target u))
      (hl : Pure.AfterResolution H β Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
      (failure : Positive51.StrictWindow P hΓ period)

theorem PatchObstruction.strict {P : ImmersedPatch J} (h : PatchObstruction P) : StrictPatch P := by
  cases h with
  | resolved hr hi hf ha hl fail => exact .resolved hr hi hf ha hl fail.strict

open scoped ENat
theorem FailedWindow.strict {n : WithBot ℕ∞} (h : FailedWindow J n) :
    ∃ P : ImmersedPatch J, 2 < topologicalKrullDim P.patch.O.X ∧
      topologicalKrullDim P.patch.O.X ≤ n ∧ StrictPatch P := by
  obtain ⟨P,hp,hd,fail⟩ := h
  exact ⟨P,hp,hd,fail.strict⟩

#print axioms FailedWindow.strict
end Positive.Whole.Component52
end
