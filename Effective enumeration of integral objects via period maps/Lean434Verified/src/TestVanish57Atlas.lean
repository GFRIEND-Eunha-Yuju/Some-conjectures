import TestVanish57Log
import TestBranch57Atlas

/-! Projective log loss over the very same singular atlas point and the supplied resolution. -/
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

section SchemeBase
variable {X I : Scheme.{0}} {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π] [IsAffine X]
    {i : I ⟶ X} [IsOpenImmersion i] {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X}

/-- Both projections are projective. `LogLossAt` also retains projectivity of
`W.morphism` and one common form for the wall and the all-model klt test. -/
def ComponentLogLoss (π : X ⟶ Sp ℂ) [LocallyOfFiniteType π] (hn : nnNormal X)
    (p : P.Y ⟶ X) (x : π.An s₀) : Prop :=
  let C := component π hn x.val.support
  ∃ (_ : IsClosedImmersion C.ι) (_ : ConnectedSpace C.toScheme)
    (_ : IsSFT (C.ι ≫ π)) (_ : IsAffine C.toScheme) (hx : x.val.support ∈ C),
    let B := baseVariety (C.ι ≫ π) (Active.nnNormal_of_open C.ι hn)
    let z := (liftPoint C x hx).val.support
    ∃ (W : BirationalModel B) (q : W.variety.scheme ⟶ (p ⁻¹ᵁ C).toScheme),
      IsProjective (p ∣_ C) ∧ IsProjective q ∧ Surjective q ∧ Birat q ∧
      W.morphism = q ≫ (p ∣_ C) ∧
      LogLossAt (base_normal _ (Active.nnNormal_of_open C.ι hn)) W z

theorem component_logLoss (hp : P.Resolves i π p) (hn : nnNormal X) (hk : ComponentKlt π hn)
    (x : π.An s₀) (h : ComponentLoss (P := P) π hn p x) :
    ComponentLogLoss (P := P) π hn p x := by
  let C := component π hn x.val.support
  obtain ⟨_,_,_,ci,_,_,_,_⟩ := component_spec π hn x.val.support
  obtain ⟨hc,hft,haf,mem,hcl,hg,Y,q,pq,sq,bq,eq,sm,_,loss⟩ := h
  let B := baseVariety (C.ι ≫ π) (Active.nnNormal_of_open C.ι hn)
  have hB : B.IsNormal := base_normal _ (Active.nnNormal_of_open C.ι hn)
  let z := (liftPoint C x mem).val.support
  have pp : IsProjective (p ∣_ C) := (restrict_resolves hp C).projective
  have py : IsProjective Y.morphism := by rw [eq]; exact IsProjective.comp _ _
  obtain ⟨W,u,pu,su,bu,eu,bad⟩ := projective_logLoss hB Y z hcl hg (hk C ci hc hft) loss
  exact ⟨ci,hc,hft,haf,mem,W,u ≫ q,pp,IsProjective.comp _ _,inferInstance,bu.comp bq,
    by rw [eu,eq,Category.assoc],bad⟩

omit [IsAffine X] [IsOpenImmersion i] in
theorem logLoss_of_component (hn : nnNormal X) (x : π.An s₀)
    (h : ComponentLogLoss (P := P) π hn p x) : LogLoss := by
  let C := component π hn x.val.support
  obtain ⟨_,hc,hft,haf,mem,W,_,_,_,_,_,_,bad⟩ := h
  let B := baseVariety (C.ι ≫ π) (Active.nnNormal_of_open C.ι hn)
  exact ⟨B,haf,base_normal _ (Active.nnNormal_of_open C.ι hn),W,(liftPoint C x mem).val.support,bad⟩
end SchemeBase

section Given
variable {I : Scheme.{0}} {i : I ⟶ J.reduced.obj.X} [IsOpenImmersion i]
    {P : Resolution.Model (i ≫ J.reduced.obj.π)} {p : P.Y ⟶ J.reduced.obj.X}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {W : Type} [AddCommGroup W] [Module ℝ W] {H : Data W}
    {β : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} [Countable Γ]
    {hΓ : Γ ≤ realIsometries H.Q} {period : J.obj.ratPt → Set (H.Domain β)}
/-- Retain the original point, its component and the projective factorisation
through the resolution over that component. No Chow replacement is needed. -/
theorem atlas_logLoss [IsAffine R.U] (hn : nnNormal J.reduced.obj.X)
    (hk : letI : IsSFT J.reduced.obj.π := J.reduced.objFT; ComponentKlt J.reduced.obj.π hn)
    (hp : P.Resolves i J.reduced.obj.π p) (hd : DenseRange i)
    (hf : ∀ c, (period ⁻¹' {c}).Finite) (ha : ∀ r, period (J.source r) = period (J.target r))
    (hl : Pure.AfterResolution H β Γ hΓ ((period ∘ J.objPoints) ∘ p.an hp.over))
    (no : ¬ ∃ L : H.Lifts.{0} β Γ hΓ J.reduced, Pure.Projects (J := J) period L) :
    letI : IsSFT J.reduced.obj.π := J.reduced.objFT
    ∃ x : J.reduced.obj.ratPt, x.val.support ∉ J.reduced.obj.π.smoothLocus ∧
      x.val.support ∉ range i ∧ ComponentLogLoss (P := P) J.reduced.obj.π hn p x := by
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  have : IsAffine (AtlasReduction.atlas R).U := isAffine_of_isAffineHom (AtlasReduction.ι R.U)
  obtain ⟨x,hs,hi,h⟩ := atlas_loss hn hk hp hd hf ha hl no
  exact ⟨x,hs,hi,component_logLoss hp hn hk x h⟩

#print axioms ComponentLogLoss
#print axioms component_logLoss
#print axioms logLoss_of_component
#print axioms atlas_logLoss
end Given
end Positive.TheoremSix.Descent56
