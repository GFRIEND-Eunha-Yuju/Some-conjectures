import TestBranch57Model
import TestDiscrepancy56Sharp
import TestDiscrepancy56Sheets
/-! A defect in the first jump quotient on the very same smooth modification. -/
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
universe u v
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

/-- Zero boundary, the actual top degree, and strict inequalities on smooth
models. No consequences concerning cohomology or covers are part of this input. -/
def ZeroKlt (X : ComplexVariety) (hX : X.IsNormal) : Prop :=
  ∃ (d : ℕ) (_ : topologicalKrullDim X.scheme = d) (ω : RationalTopForms X d)
    (K : WeilDivisor X.scheme) (hQ : IsQCartier X.scheme (rationalize X.scheme K + 0)),
    IsDivisorOfForm X d ω K ∧
      ∀ Y : BirationalModel X, Smooth Y.variety.structural →
        ∃ KY : WeilDivisor Y.variety.scheme,
          IsDivisorOfForm Y.variety d (fieldPullback Y.fieldEquiv d ω) KY ∧
          ∀ E : PrimeDivisor Y.variety.scheme, (-1 : ℚ) < (KY E : ℚ) -
            pullbackQCartier hX Y.morphism (rationalize X.scheme K + 0) hQ E

variable {X : ComplexVariety} [IsAffine X.scheme]

/-- A common first threshold on the downstairs and upstairs models. The ideal
is given by order conditions, not by a bound on the number of sheets. -/
def JumpLoss (hX : X.IsNormal) (Y : BirationalModel X) (x : X.scheme) : Prop :=
  ∃ (d : ℕ) (_ : topologicalKrullDim X.scheme = d) (ω : RationalTopForms X d)
    (K : WeilDivisor X.scheme) (hQ : IsQCartier X.scheme (rationalize X.scheme K + 0))
    (KY M : WeilDivisor Y.variety.scheme) (c : ℚ),
      IsDivisorOfForm X d ω K ∧
      IsDivisorOfForm Y.variety d (fieldPullback Y.fieldEquiv d ω) KY ∧
      (∀ E, IsLeast (ordersAt Y.morphism x E) (M E)) ∧ 0 < c ∧
      let A := discrepancy hX K hQ Y KY
      (∀ E, -1 ≤ A E - c * (M E : ℚ)) ∧ (∃ E, A E - c * (M E : ℚ) = -1) ∧
      (∀ t : ℚ, t < c → ∀ E, 0 ≤ rounded A M t E) ∧
      (∀ s : Γ(X.scheme, ⊤), passes (rounded A M c) (Y.morphism.appTop s) ↔
        s ∈ (X.scheme.toSpecΓ x).asIdeal) ∧
      (letI := (scalars X).toAlgebra
       Module.finrank ℂ (Γ(X.scheme, ⊤) ⧸ (X.scheme.toSpecΓ x).asIdeal) = 1) ∧
      ∃ (Z : Scheme.{0}) (_ : AlgebraicGeometry.IsIntegral Z) (_ : IsNoetherian Z)
        (p : Z ⟶ Y.variety.scheme) (_ : IsFinite p) (_ : Etale p),
        letI := dominant p
        let g := p ≫ Y.morphism
        letI := g.appTop.hom.toAlgebra
        letI := (g.appTop.hom.comp (scalars X)).toAlgebra
        let B := rationalize Z (lift p KY) -
          pullbackQCartier hX g (rationalize X.scheme K + 0) hQ
        IsFinite (Spec.map g.appTop) ∧
        (∀ F, IsLeast (ordersAt g x F) (lift p M F)) ∧
        (∀ t : ℚ, t < c → ∀ s : Γ(Z, ⊤), passes (rounded B (lift p M) t) s) ∧
        ∃ J : Ideal Γ(Z, ⊤), (∀ s, s ∈ J ↔ passes (rounded B (lift p M) c) s) ∧
          J = (⨅ b : branches g x, b.1.asIdeal) ∧
          let r := Module.finrank ℂ (Γ(Z, ⊤) ⧸ J)
          r = Nat.card (branches g x) ∧ 0 < r ∧ r ∣ sheetDegree p ∧
            2 * r ≤ sheetDegree p ∧ r < sheetDegree p

theorem jump_loss (hX : X.IsNormal) (hk : ZeroKlt X hX)
    (Y : BirationalModel X) [Smooth Y.variety.structural] (x : X.structural.An s₀)
    (hx : IsClosed ({x.val.support} : Set X.scheme)) (hxg : genericPoint X.scheme ≠ x.val.support)
    (fibre : PointFibre Y x.val.support) (above : Nonempty (Y.morphism.An x.val))
    (bad : HalfDefect Y.morphism x.val) : JumpLoss hX Y x.val.support := by
  obtain ⟨d,dim,ω,K,hQ,hω,hklt⟩ := hk
  obtain ⟨KY,M,c,hky,hm,hc,hl,he,hb,hbase,hr,hcov⟩ :=
    klt_stein hX d ω K hQ ⟨hω,hklt⟩ Y x.val.support hx hxg fibre.2
  obtain ⟨z⟩ := above
  obtain ⟨Z,j,fj,ej,iz,nz,h⟩ := bad z
  obtain ⟨hfin,ho,ht,J,hJ,hker,hrank,_,_⟩ := hcov j
  refine ⟨d,dim,ω,K,hQ,KY,M,c,hω,hky,hm,hc,hl,he,hb,hbase,hr,Z,iz,nz,j,fj,ej,
    hfin,ho,ht,J,hJ,hker,hrank,?_⟩
  rw [hrank,sheetDegree_eq_card_an j z.val]
  obtain ⟨hpos,hdiv,hle⟩ := h
  exact ⟨hpos,hdiv,hle,lt_of_lt_of_le (by omega) hle⟩

#print axioms ZeroKlt
#print axioms JumpLoss
#print axioms jump_loss
end Positive.TheoremSix.Descent56
