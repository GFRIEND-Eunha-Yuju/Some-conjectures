import TestBranch57Change
/-! Half-degree loss persists after a projective smooth refinement. -/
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
variable {A B T X I Z : Scheme.{0}}
open private birat_etale from TestKltGeometry44SNC

/-- The number of geometric sheets is evaluated at the given complex point,
not inferred from flatness of the finite Stein map. -/
def HalfDefect {Y : Scheme.{0}} (f : Y ⟶ X) (x : X.pt ℂ) : Prop :=
  ∀ z : f.An x, ∃ (B : Scheme.{0}) (j : B ⟶ Y) (_ : IsFinite j) (_ : Etale j),
    AlgebraicGeometry.IsIntegral B ∧ IsNoetherian B ∧
    let b := Nat.card (branches (j ≫ f) x.support)
    let d := Nat.card (j.An z.val)
    0 < b ∧ b ∣ d ∧ 2 * b ≤ d

variable {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π] [IsAffine X]
    {i : I ⟶ X} [IsOpenImmersion i] {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X}

private theorem integral_of_birat {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral A]
    (m : Y ⟶ A) (bm : Birat m) (f : Y ⟶ Sp ℂ) [Smooth f] :
    AlgebraicGeometry.IsIntegral Y := by
  obtain ⟨U,k,ho,hd,ho',hd'⟩ := bm
  have : Nonempty U := (k ≫ m).denseRange.nonempty
  have := isIntegral_of_isOpenImmersion (k ≫ m)
  have := irreducibleSpace_of_isDominant k
  exact f.isIntegral_of_smooth

/-- Each basepoint on the refined model uses the detector for its image
on the given resolution. The pullback is integral by the common dense open. -/
theorem pull_defect (hp : P.Resolves i π p) (x : π.An s₀)
    (bad : ∀ a : ↥(p.an hp.over ⁻¹' {x}),
      ∃ (A : Scheme.{0}) (e : A ⟶ P.Y) (_ : IsFinite e) (_ : Etale e),
        AlgebraicGeometry.IsIntegral A ∧ IsNoetherian A ∧
        let b := Nat.card (branches (e ≫ p) x.val.support)
        let d := Nat.card (e.An a.val.val)
        0 < b ∧ b ∣ d ∧ 2 * b ≤ d)
    (q : Z ⟶ P.Y) [IsProjective q] (bq : Birat q) (sm : Smooth (q ≫ P.π)) :
    HalfDefect (q ≫ p) x.val := by
  intro z
  have hz : p.pt (q.pt z.val) = x.val := by rw [← Scheme.pt.pt_comp,z.property]
  have hz' : P.π.pt (q.pt z.val) = s₀ := by rw [← hp.over,Scheme.pt.pt_comp,hz,x.property]
  let a : ↥(p.an hp.over ⁻¹' {x}) := ⟨⟨q.pt z.val,hz'⟩,Subtype.ext hz⟩
  obtain ⟨A,e,fe,ee,ia,na,h⟩ := bad a
  let j := pullback.fst q e
  let m := pullback.snd q e
  have cm : j ≫ q = m ≫ e := pullback.condition
  have bm : Birat m := birat_etale q bq e
  have : IsProjective m := inferInstance
  have := IsProjective.isProper m
  have : Smooth (m ≫ e ≫ P.π) := by rw [← Category.assoc, ← cm, Category.assoc]; infer_instance
  have ib := integral_of_birat m bm (m ≫ e ≫ P.π)
  have nb : IsNoetherian (pullback q e) := by
    have : IsLocallyNoetherian (pullback q e) := LocallyOfFiniteType.isLocallyNoetherian m
    have : CompactSpace ↥(pullback q e) := QuasiCompact.compactSpace_of_compactSpace m
    exact {}
  refine ⟨_,j,inferInstance,inferInstance,ib,nb,?_⟩
  have hs : Nat.card (j.An z.val) = Nat.card (e.An a.val.val) :=
    Nat.card_congr (baseSheets q e z.val)
  have hc : Nat.card (branches (j ≫ q ≫ p) x.val.support) =
      Nat.card (branches (e ≫ p) x.val.support) := by
    rw [← Category.assoc,cm,Category.assoc]
    exact modified_count hp e m bm ‹_› x
  rw [hc, hs]
  exact h

#print axioms pull_defect
end Positive.TheoremSix.Descent56
