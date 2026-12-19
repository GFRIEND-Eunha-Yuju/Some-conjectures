import DengPluckerPower

noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading

namespace Positive.Active
namespace Deng.MetricCocycle

/-- Length is continuous in every regular frame, even if the raw weight is not. -/
def RegularWeight {X : Type} [TopologicalSpace X] [Plots X] (L : HolLine X) (w : X → ℝ) : Prop :=
  ∀ (u : (HolSheaf X).Rawˣ) (x : X), L.RegAt x u →
    ContinuousAt (fun y => ‖vals u.val y‖ * w y) x

end Deng.MetricCocycle

open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback

namespace SelectedFrame.Restriction
open scoped TensorProduct
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate PolyDisc Metric LocalFrames Deng Deng.MetricCocycle
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false

variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    {Y A : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : A ⟶ P.O} {m : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) m)

local notation "Ω" => {x : D.Z.ratPt // x.val.support ∉ D.boundary.divisor}
local notation "𝓘" => r.ResolvedPluckerChart h D

/-- Take the positive square root in a graph frame, then change the frame of
its tensor power by the holomorphic ratio. -/
theorem griffiths_regularWeight (v : Ω → ℝ) (hv : ∀ p, 0 < v p)
    (hm : ∀ (I : 𝓘) (p : Ω), p.val ∈ I.domain → I.metric p.val =
      (length v ((r.griffithsCocycle h D).frame I) p) ^ 2) (n : ℕ) :
    RegularWeight (r.griffithsLine h D ^ n) (v ^ n) := by
  intro u x hu
  let C := r.griffithsCocycle h D
  obtain ⟨I, hx⟩ := C.cover x
  have hmcont : ContinuousAt (fun p : Ω => I.metric p.val) x :=
    (I.smooth_metric (p := x.val) hx).continuousAt.comp continuous_subtype_val.continuousAt
  have hc : ContinuousAt (length v (C.frame I)) x := by
    refine hmcont.sqrt.congr ?_
    filter_upwards [(C.opened I).eventually_mem hx] with p hp
    change Real.sqrt (I.metric p.val) = length v (C.frame I) p
    rw [hm I p hp]
    exact Real.sqrt_sq (mul_nonneg (norm_nonneg _) (hv p).le)
  have he : (r.griffithsLine h D ^ n).RegAt x (C.frame I ^ n : (HolSheaf Ω).Rawˣ) :=
    (C.regular hx).pow n
  refine ((holAt_ratio hu he).continuousAt.norm.mul (hc.pow n)).congr ?_
  filter_upwards with p
  change ‖(vals u.val / vals (C.frame I ^ n).val) p‖ * (length v (C.frame I) p) ^ n =
    ‖vals u.val p‖ * (v ^ n) p
  simp only [Pi.div_apply, Units.val_pow_eq_pow_val, map_pow, Pi.pow_apply, norm_div,
    norm_pow, MetricCocycle.length, mul_pow]
  rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero n (norm_ne_zero_iff.mpr (vals_ne (C.frame I) p)))]

end SelectedFrame.Restriction
end Positive.Active
end
