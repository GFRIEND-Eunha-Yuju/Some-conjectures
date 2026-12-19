import TestBranch57Pull
import TestRank57Model
import TestPoint57Model
/-! The defective detector on the same effective-base model. -/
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
open private support_closed from TestPoint57

variable {X : ComplexVariety} [IsAffine X.scheme] {I : Scheme.{0}} {i : I ⟶ X.scheme}
    [IsOpenImmersion i] {P : Resolution.Model (i ≫ X.structural)} {p : P.Y ⟶ X.scheme}

omit [IsAffine X.scheme] in
/-- The centre is not generic. This only uses the given dense open. -/
theorem outside_generic (hd : DenseRange i) (x : X.scheme) (hx : x ∉ range i) :
    genericPoint X.scheme ≠ x := by
  obtain ⟨u⟩ := hd.nonempty
  intro h
  apply hx
  rw [← h]
  exact (genericPoint_specializes (i u)).mem_open i.isOpenMap.isOpen_range (mem_range_self u)

/-- Refine once, before choosing any finite étale cover, and retain the
relation to the given resolution. Nonemptiness is part of the conclusion. -/
theorem defect_model (hp : P.Resolves i X.structural p) (hd : DenseRange i)
    (x : X.structural.An s₀) (hx : x.val.support ∉ range i)
    (bad : ∀ a : ↥(p.an hp.over ⁻¹' {x}),
      ∃ (A : Scheme.{0}) (e : A ⟶ P.Y) (_ : IsFinite e) (_ : Etale e),
        AlgebraicGeometry.IsIntegral A ∧ IsNoetherian A ∧
        let b := Nat.card (branches (e ≫ p) x.val.support)
        let d := Nat.card (e.An a.val.val)
        0 < b ∧ b ∣ d ∧ 2 * b ≤ d) :
    IsClosed ({x.val.support} : Set X.scheme) ∧ genericPoint X.scheme ≠ x.val.support ∧
    ∃ (Y : BirationalModel X) (q : Y.variety.scheme ⟶ P.Y),
      IsProjective q ∧ Surjective q ∧ Birat q ∧ Y.morphism = q ≫ p ∧
      Smooth Y.variety.structural ∧ PointFibre Y x.val.support ∧
      Nonempty (Y.morphism.An x.val) ∧ HalfDefect Y.morphism x.val := by
  obtain ⟨Y,q,pr,sur,bq,eq,sm,snc⟩ := refine_point_model (X := X) hp hd x hx
  have hsm : Smooth (q ≫ P.π) := by
    rw [← hp.over,← Category.assoc,← eq,Y.over_base]; exact sm
  have := hp.projective
  have := IsProjective.isProper p
  have := surjective_of_resolves hp hd
  have := IsProjective.isProper q
  refine ⟨support_closed x,outside_generic (X := X) hd _ hx,Y,q,pr,sur,bq,eq,sm,snc,?_,?_⟩
  · rw [eq]
    obtain ⟨z,hz⟩ := (q ≫ p).ac_surjective x.val
    exact ⟨⟨z,hz⟩⟩
  · rw [eq]
    exact pull_defect hp x bad q bq hsm

#print axioms outside_generic
#print axioms defect_model
end Positive.TheoremSix.Descent56
