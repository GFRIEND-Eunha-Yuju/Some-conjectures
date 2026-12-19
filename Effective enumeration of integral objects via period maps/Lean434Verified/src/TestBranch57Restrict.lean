import TestBranch57Defect
import TestPoint57Component
/-! A finite exceptional loop detector survives restriction to an open containing the centre. -/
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
open Positive.Point57

private theorem surj_loop {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) (a : A) : Function.Surjective (FundamentalGroup.map (⟨e,e.continuous⟩ : C(A,B)) a) := by
  intro γ
  obtain ⟨l,hl⟩ : ∃ l : _root_.Path (e a) (e a), FundamentalGroup.fromPath (.mk l) = γ :=
    Quotient.exists_rep γ.toPath
  subst γ
  let k : _root_.Path a a := (l.map e.symm.continuous).cast (e.symm_apply_apply a).symm
    (e.symm_apply_apply a).symm
  refine ⟨FundamentalGroup.fromPath (.mk k), ?_⟩
  change Path.Homotopic.Quotient.mk (k.map e.continuous) = Path.Homotopic.Quotient.mk l
  exact congrArg Path.Homotopic.Quotient.mk (show k.map e.continuous = l by
    ext t; exact e.apply_symm_apply (l t))

/-- The new quotient is the actual image, so surjectivity does not require
any assumption on the map of ambient fundamental groups. -/
theorem restrict_detector {Y T : Type} [TopologicalSpace Y] [TopologicalSpace T]
    {S : Set Y} {U : Set T} (f : C(T,Y)) (e : U ≃ₜ S) (comm : ∀ a, (e a).val = f a.val)
    (a : U) (q : FiniteImage (FundamentalGroup Y (e a).val))
    (γ : FundamentalGroup S (e a)) (hγ : restricted (e a) q γ ≠ 1) :
    ∃ (q' : FiniteImage (FundamentalGroup T a.val)) (δ : FundamentalGroup U a),
      restricted a q' δ ≠ 1 := by
  obtain ⟨δ,rfl⟩ := surj_loop e a γ
  let j : C(S,Y) := ⟨Subtype.val,continuous_subtype_val⟩
  let k : C(U,T) := ⟨Subtype.val,continuous_subtype_val⟩
  let ρ := q.map.comp (FundamentalGroup.mapOfEq f (comm a).symm)
  let q' : FiniteImage (FundamentalGroup T a.val) :=
    ⟨ρ.range,ρ.rangeRestrict,ρ.rangeRestrict_surjective⟩
  refine ⟨q',δ,fun h ↦ hγ ?_⟩
  have hh : q.map (FundamentalGroup.mapOfEq f (comm a).symm (FundamentalGroup.map k a δ)) = 1 :=
    congrArg (fun x : ρ.range ↦ x.val) h
  refine Eq.trans (congrArg q.map ?_) hh
  change (δ.toPath.map (⟨e,e.continuous⟩ : C(U,S))).map j = _
  rw [← Path.Homotopic.Quotient.map_comp]
  have eq : j.comp (⟨e,e.continuous⟩ : C(U,S)) = f.comp k := ContinuousMap.ext comm
  have aux (b : C(U,Y)) (hb : b = f.comp k) : δ.toPath.map b =
      FundamentalGroup.mapOfEq f (show f (k a) = b a from DFunLike.congr_fun hb.symm a)
        (FundamentalGroup.map k a δ) := by
    subst b
    rw [Path.Homotopic.Quotient.map_comp, FundamentalGroup.mapOfEq_apply]
    simp only [Path.Homotopic.Quotient.cast_rfl_rfl]
    rfl
  exact aux _ eq

#print axioms restrict_detector
end Positive.TheoremSix.Descent56
