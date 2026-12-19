import TestVanish57Atlas
import TestBranch57Program

/-! Mark the failed period data, resolution, component and point in a single witness. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Analytic OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.External Q478.Res Q478.Res.Glue Q478.Cover
open Positive Positive.Active Positive.ResolutionGerms Positive.ResolutionAnalytic
open Positive.Whole Positive.Whole.Seven44 Positive.Whole.ConnectedCurve Positive.PathGeneration
open scoped Classical TensorProduct ENat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 850000
namespace Positive.TheoremSix.Descent56
open FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading GenericQuotient
local notation "s₀" => Sp.pt (RingHom.id ℂ)
variable {R : Atlas (Sp ℂ)} {J : ComplexAtlas R}

open Isolated Isolated.Normal46 Isolated.Normal50
open Positive.ResolutionFinite Positive.ResolutionArrows OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.Geo Positive.PathGeneration.LocalSystem
open KltTopology KltGerm KltTransport KltFibre KltFibrePrime KltLocalFixed Klt56 KltDescent
open Q478.Discrepancy56
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Positive.Point57

/-- One constructor retains the *same* resolution in the period promise and
in the factorisation of the log modification. No unrelated bad model suffices. -/
inductive AtlasLogLoss {R : Atlas (Sp ℂ)} (J : ComplexAtlas R) : Prop where
  | resolved [IsAffine R.U] (hn : nnNormal J.reduced.obj.X)
      (hk : letI : IsSFT J.reduced.obj.π := J.reduced.objFT; ComponentKlt J.reduced.obj.π hn)
      {I : Scheme.{0}} {i : I ⟶ J.reduced.obj.X} [IsOpenImmersion i]
      {P : Resolution.Model (i ≫ J.reduced.obj.π)} {p : P.Y ⟶ J.reduced.obj.X}
      {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
      {W : Type} [AddCommGroup W] [Module ℝ W] {H : Data W}
      {β : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} [Countable Γ]
      {hΓ : Γ ≤ realIsometries H.Q} {period : J.obj.ratPt → Set (H.Domain β)}
      (hp : P.Resolves i J.reduced.obj.π p) (hd : DenseRange i)
      (hf : ∀ c, (period ⁻¹' {c}).Finite) (ha : ∀ r, period (J.source r) = period (J.target r))
      (hl : Pure.AfterResolution H β Γ hΓ ((period ∘ J.objPoints) ∘ p.an hp.over))
      (no : ¬ Nonempty (RealLocalLift.{0} J))
      (x : J.reduced.obj.ratPt)
      (hs : letI : IsSFT J.reduced.obj.π := J.reduced.objFT
            x.val.support ∉ J.reduced.obj.π.smoothLocus)
      (hi : x.val.support ∉ range i)
      (loss : letI : IsSFT J.reduced.obj.π := J.reduced.objFT
              ComponentLogLoss (P := P) J.reduced.obj.π hn p x)

theorem atlasLogLoss_of_noLift [IsAffine R.U] (hn : nnNormal J.reduced.obj.X)
    (hk : letI : IsSFT J.reduced.obj.π := J.reduced.objFT; ComponentKlt J.reduced.obj.π hn)
    (h : SevenPeriod J) (no : ¬ Nonempty (RealLocalLift.{0} J)) : AtlasLogLoss J := by
  cases h with
  | @resolved I i oi P p V _ _ _ W _ _ H β Γ _ hΓ period hp hd hf ha hl =>
    have bad : ¬ ∃ L : H.Lifts.{0} β Γ hΓ J.reduced, Pure.Projects (J := J) period L := by
      rintro ⟨L,_⟩
      exact no ⟨{W := W, V := V, b := β, datum := H, Γ := Γ, pres := hΓ, charts := L}⟩
    obtain ⟨x,hs,hi,loss⟩ := atlas_logLoss hn hk hp hd hf ha hl bad
    exact .resolved hn hk hp hd hf ha hl no x hs hi loss

/-- Forgetting the arithmetic chart does not discard the failure on this atlas. -/
theorem AtlasLogLoss.spec (h : AtlasLogLoss J) :
    SevenPeriod J ∧ isolatedOrKlt J ∧ ¬ Nonempty (RealLocalLift.{0} J) ∧ LogLoss := by
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  cases h with
  | resolved hn hk hp hd hf ha hl no x _ _ loss =>
    exact ⟨.resolved hp hd hf ha hl, Or.inr ⟨hn,hk⟩, no, logLoss_of_component hn x loss⟩

#print axioms AtlasLogLoss
#print axioms atlasLogLoss_of_noLift
#print axioms AtlasLogLoss.spec
end Positive.TheoremSix.Descent56
