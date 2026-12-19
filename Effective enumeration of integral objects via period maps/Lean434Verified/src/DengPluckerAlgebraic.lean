import DengPluckerLine
import DengExtendCocycle

noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback

namespace SelectedFrame.Restriction
open scoped TensorProduct
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 850000
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    (a : B ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀))

open PolyDisc
open Metric LocalFrames
variable {Y A : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : A ⟶ P.O} {m n : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) m)

/-! # Algebraic realization with the original determinant frames

The statement on the whole model in this file applies when no selected
component meets a complex point. It does not require the full boundary to
be empty, nor a prescribed algebraization or a prescribed gauge. -/

open Deng OAI.NumberTheory.Transcendence.PeriodRelations.Picard
attribute [local instance] SheetModel.smooth SheetModel.proj SheetModel.integral
local notation "𝓘" => r.ResolvedPluckerChart h D
variable (he : ∀ x : D.Z.ratPt, x.val.support ∉ D.boundary.divisor)

include he in
private theorem cover_full (p : D.Z.ratPt) : ∃ I : 𝓘, p ∈ I.domain := by
  obtain ⟨I,hI,_⟩ := ResolvedPluckerChart.through r h D (he p) Filter.univ_mem
  exact ⟨I,hI ▸ I.mem_domain⟩

def griffithsFull (he : ∀ x : D.Z.ratPt, x.val.support ∉ D.boundary.divisor) :
    HolCocycle D.Z.ratPt 𝓘 where
  domain I := I.domain
  opened I := I.open_domain
  cover := r.cover_full h D he
  factor I K := I.factor K
  hol I K _ hi hk := I.hol_factor K ⟨hi,hk⟩
  ne I K _ hi hk := I.factor_ne K hi hk
  cocycle I K T _ hi hk ht := I.factor_comp K T hi hk ht

def jumpFull (he : ∀ x : D.Z.ratPt, x.val.support ∉ D.boundary.divisor) :
    HolCocycle D.Z.ratPt 𝓘 where
  domain I := I.domain
  opened I := I.open_domain
  cover := r.cover_full h D he
  factor I K := I.jumpFactor K
  hol I K _ hi hk := I.hol_jumpFactor K ⟨hi,hk⟩
  ne I K _ hi hk := I.jumpFactor_ne K hi hk
  cocycle I K T _ hi hk ht := I.jumpFactor_comp K T hi hk ht

/-- The algebraic representative and its analytic local frames realize both
complex transition germs and positive squared lengths, in the same gauge. -/
theorem griffiths_algebraic :
    ∃ (N : D.Z.X.Line) (u : 𝓘 → (HolSheaf D.Z.ratPt).Rawˣ) (w : D.Z.ratPt → ℝ),
      (D.Z.holLine cxPt N).Isomorphic (r.griffithsFull h D he).line ∧ (∀ x, 0 < w x) ∧
      (∀ (I : 𝓘) x, x ∈ I.domain → (D.Z.holLine cxPt N).RegAt x (u I) ∧
        I.metric x = ‖vals (u I).val x‖ ^ 2 * w x) ∧
      ∀ (I K : 𝓘) x, x ∈ I.domain → x ∈ K.domain → holGerm x (I.factor K) =
        (↑((u K)⁻¹) * (u I).val : (HolSheaf D.Z.ratPt).Raw) x := by
  let C := r.griffithsFull h D he
  obtain ⟨w,hw,hm⟩ := C.glue_metric (fun I => I.metric)
    (fun I _ hi => I.metric_pos hi) (fun I K _ hi hk => I.metric_glue K hi hk)
  obtain ⟨N,e⟩ := AnalyticLine.algebraize D.Z C.line
  obtain ⟨v,hv⟩ := e.symm
  refine ⟨N,fun I => v * C.frame I,fun x => w x / ‖vals v.val x‖ ^ 2,e,
    fun x => div_pos (hw x) (pow_pos (norm_pos_iff.mpr (vals_ne v x)) 2), ?_, ?_⟩
  · intro I x hi
    constructor
    · rw [← hv, Units.val_mul]
      exact LineBundle.regAt_principal_mul.mpr (C.regular hi)
    · have hn := norm_ne_zero_iff.mpr (vals_ne v x)
      rw [show I.metric x = _ from hm I x hi, Units.val_mul, map_mul, Pi.mul_apply,
        norm_mul, mul_pow]
      field_simp
  · intro I K x hi hk
    have hu : (v * C.frame K)⁻¹ * (v * C.frame I) = (C.frame K)⁻¹ * C.frame I := by
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    rw [← Units.val_mul, hu]
    exact C.germ_ratio hi hk

theorem jump_algebraic :
    ∃ (N : D.Z.X.Line) (u : 𝓘 → (HolSheaf D.Z.ratPt).Rawˣ),
      (D.Z.holLine cxPt N).Isomorphic (r.jumpFull h D he).line ∧
      (∀ (I : 𝓘) x, x ∈ I.domain → (D.Z.holLine cxPt N).RegAt x (u I)) ∧
      ∀ (I K : 𝓘) x, x ∈ I.domain → x ∈ K.domain → holGerm x (I.jumpFactor K) =
        (↑((u K)⁻¹) * (u I).val : (HolSheaf D.Z.ratPt).Raw) x :=
  ExtendCocycle.realize (r.jumpFull h D he)

#print axioms griffiths_algebraic
#print axioms jump_algebraic
end SelectedFrame.Restriction
end Positive.Active
end
