import HiggsPluckerFrame
import DengHolCocycle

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

/-! # The analytic Griffiths line on the resolved complement

The complement used here includes the *omitted* components of the SNC
boundary. The selected divisor is still removed. The graph bases and their
changes of marking are those of the effective centralizer, not lifts chosen
independently on overlaps. All repeated steps are counted in the metric line.
-/
open Deng OAI.NumberTheory.Transcendence.PeriodRelations.Picard
local notation "Ω" => {x : D.Z.ratPt // x.val.support ∉ D.boundary.divisor}
local notation "𝓘" => r.ResolvedPluckerChart h D

private theorem resolved_cover (p : Ω) : ∃ I : 𝓘, p.val ∈ I.domain := by
  obtain ⟨I,hI,_⟩ := ResolvedPluckerChart.through r h D p.property Filter.univ_mem
  exact ⟨I,hI ▸ I.mem_domain⟩

/-- The full product of filtration determinants on the resolved complement. -/
def griffithsCocycle : HolCocycle Ω 𝓘 where
  domain I := Subtype.val ⁻¹' I.domain
  opened I := I.open_domain.preimage continuous_subtype_val
  cover := r.resolved_cover h D
  factor I K p := I.factor K p.val
  hol I K _ hi hk := (I.hol_factor K ⟨hi,hk⟩).comp regAt_subtype_val
  ne I K _ hi hk := I.factor_ne K hi hk
  cocycle I K T _ hi hk ht := I.factor_comp K T hi hk ht

/-- The product only over strict jumps is a separate analytic line. -/
def jumpCocycle : HolCocycle Ω 𝓘 where
  domain I := Subtype.val ⁻¹' I.domain
  opened I := I.open_domain.preimage continuous_subtype_val
  cover := r.resolved_cover h D
  factor I K p := I.jumpFactor K p.val
  hol I K _ hi hk := (I.hol_jumpFactor K ⟨hi,hk⟩).comp regAt_subtype_val
  ne I K _ hi hk := I.jumpFactor_ne K hi hk
  cocycle I K T _ hi hk ht := I.jumpFactor_comp K T hi hk ht

def griffithsLine : HolLine Ω := (r.griffithsCocycle h D).line

def jumpLine : HolLine Ω := (r.jumpCocycle h D).line

/-- Holomorphic local frames, with the actual determinant transition germs,
and the positive squared metric in those same frames. -/
theorem griffithsLine_spec :
    ∃ (u : 𝓘 → (HolSheaf Ω).Rawˣ) (w : Ω → ℝ), (∀ p, 0 < w p) ∧
      (∀ (I : 𝓘) (p : Ω), p.val ∈ I.domain →
        (r.griffithsLine h D).RegAt p (u I) ∧ I.metric p.val = ‖vals (u I).val p‖ ^ 2 * w p) ∧
      ∀ (I K : 𝓘) (p : Ω), p.val ∈ I.domain → p.val ∈ K.domain →
        holGerm p (fun q : Ω => I.factor K q.val) =
          (↑((u K)⁻¹) * (u I).val : (HolSheaf Ω).Raw) p := by
  let C := r.griffithsCocycle h D
  obtain ⟨w,hw,hm⟩ := C.glue_metric (fun I p => I.metric p.val)
    (fun I _ hp => I.metric_pos hp) (fun I K _ hi hk => I.metric_glue K hi hk)
  exact ⟨C.frame, w, hw, fun _ _ hi => ⟨C.regular hi,hm _ _ hi⟩,
    fun _ _ _ hi hk => C.germ_ratio hi hk⟩

theorem jumpLine_spec :
    ∃ u : 𝓘 → (HolSheaf Ω).Rawˣ,
      (∀ (I : 𝓘) (p : Ω), p.val ∈ I.domain → (r.jumpLine h D).RegAt p (u I)) ∧
      ∀ (I K : 𝓘) (p : Ω), p.val ∈ I.domain → p.val ∈ K.domain →
        vals (u I).val p = I.jumpFactor K p.val * vals (u K).val p := by
  let C := r.jumpCocycle h D
  exact ⟨C.frame,fun _ _ hi => C.regular hi,fun _ _ _ hi hk => C.transition hi hk⟩

#print axioms griffithsLine_spec
#print axioms jumpLine_spec
end SelectedFrame.Restriction
end Positive.Active
end
