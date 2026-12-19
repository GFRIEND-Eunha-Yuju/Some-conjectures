import DengGraphNormalized
import DengPositiveMetricTwist
import DengLengthContinuous
import DengLineMonic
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
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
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
open Deng OAI.NumberTheory.Transcendence.PeriodRelations.Picard
local notation "Ω" => {x : D.Z.ratPt // x.val.support ∉ D.boundary.divisor}
local notation "𝓘" => r.ResolvedPluckerChart h D
namespace ResolvedPluckerChart
variable {r h D} (I K : r.ResolvedPluckerChart h D) {p : D.Z.ratPt}
open Deng.GradeDet Deng.TensorBlocks Deng.GriffithsPower
local notation "S₊" => Finset.Ioc (0 : ℤ) (2 * width M)
local notation "E₀" => chartSpace G b F.A F.q F.i₀
variable (n : ℕ) {x : {z : D.Z.ratPt // z.val.support ∉ D.boundary.divisor}}
local notation "u₊" => r.graphGradeRanks h
local notation "d₊" => r.graphStepRanks h
local notation "w₊" => weight (S₊)
local notation "σ₊" => sizeAt n (w₊) (u₊)
local notation "p₊" => index n (w₊) (u₊)

/-! # Intrinsic length and growth of the positive line in the tensor variation

The anchor only specifies a gauge. A formula for *every* admissible chart
allows us to change the chart at each point of a punctured neighbourhood.
Continuity is asserted for regular sections, not for raw frames or the anchor. -/
open Deng.MetricCocycle
local notation "Δ" => D.boundary.divisor
local notation "w" => r.positiveWeight h D
local notation "C₊" => r.positiveCocycle h D

theorem gradeSection_length (hi : x.val ∈ I.domain) (s : (HolSheaf Ω).Raw) :
    tensorHodgeNorm (I.patch.flag x.val) (I.gradeSection n hi s) =
      ‖vals s x‖ * (w x) ^ n := by
  apply (sq_eq_sq₀ (show 0 ≤ tensorHodgeNorm (I.patch.flag x.val) (I.gradeSection n hi s) from norm_nonneg _) (mul_nonneg (norm_nonneg _)
    (pow_nonneg (r.positiveWeight_pos h D x).le n))).mp
  rw [I.gradeSection_hodge_sq n hi, r.positiveWeight_sq h D I x hi,
    pow_right_comm (MetricCocycle.length _ _ _) 2 n, ← mul_pow]
  simp only [coefficient, Units.val_pow_eq_pow_val, map_pow, Pi.pow_apply, norm_div,
    norm_pow, MetricCocycle.length, mul_pow]
  rw [← mul_assoc, ← mul_pow, div_mul_cancel₀ _ (pow_ne_zero n (norm_ne_zero_iff.mpr (vals_ne ((C₊).frame I) x)))]

theorem normalizedGraph_length (hi : x.val ∈ I.domain) (s : (HolSheaf Ω).Raw) :
    tensorHodgeNorm (I.patch.flag x.val) (I.normalizedGraph n s x) =
      ‖vals s x‖ * (w x) ^ n :=
  (I.normalizedGraph_hodge_eq n hi s).trans (I.gradeSection_length n hi s)

theorem normalizedGraph_length_unit (hi : x.val ∈ I.domain) (u : (HolSheaf Ω).Rawˣ) :
    tensorHodgeNorm (I.patch.flag x.val) (I.normalizedGraph n u.val x) =
      MetricCocycle.length ((w) ^ n) u x := I.normalizedGraph_length n hi u.val

theorem continuousAt_positiveMetric (hi : x.val ∈ I.domain) :
    ContinuousAt (fun p : Ω ↦ I.positiveMetric p.val) x := by
  have hm : ContinuousAt (fun p : Ω ↦ I.metric p.val) x :=
    (I.smooth_metric (p := x.val) hi).continuousAt.comp continuous_subtype_val.continuousAt
  refine (hm.div_const I.flatGram).congr ?_
  filter_upwards [((C₊).opened I).eventually_mem (show x ∈ (C₊).domain I from hi)] with p hp
  change I.metric p.val / I.flatGram = I.positiveMetric p.val
  rw [I.metric_split hp, mul_div_cancel_left₀ _ I.flatGram_pos.ne']

theorem continuousAt_positiveLength {s : (HolSheaf Ω).Raw} (hi : x.val ∈ I.domain)
    (hs : (r.positiveLine h D ^ n).RegAt x s) :
    ContinuousAt (fun p : Ω ↦ ‖vals s p‖ * (w p) ^ n) x := by
  refine ((I.coefficient_hol n hi hs).continuousAt.norm.mul
    ((I.continuousAt_positiveMetric hi).sqrt.pow n)).congr ?_
  filter_upwards [((C₊).opened I).eventually_mem (show x ∈ (C₊).domain I from hi)] with p hp
  change ‖I.coefficient n s p‖ * Real.sqrt (I.positiveMetric p.val) ^ n = ‖vals s p‖ * (w p) ^ n
  change p.val ∈ I.domain at hp
  rw [← I.gradeSection_length n (x := p) hp]
  apply (sq_eq_sq₀ (mul_nonneg (norm_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) n))
    (show 0 ≤ tensorHodgeNorm (I.patch.flag p.val) (I.gradeSection n hp s) from norm_nonneg _)).mp
  rw [I.gradeSection_hodge_sq n hp, mul_pow, pow_right_comm (Real.sqrt _) n 2, Real.sq_sqrt (I.positiveMetric_pos hp).le]
end ResolvedPluckerChart

open Deng.MetricCocycle Deng.GradeDet
local notation "Δ" => D.boundary.divisor
local notation "w" => r.positiveWeight h D
local notation "C₊" => r.positiveCocycle h D
variable (n : ℕ)
theorem positive_regularWeight : RegularWeight (r.positiveLine h D ^ n) ((w) ^ n) := by
  intro u x hu
  obtain ⟨I, hi⟩ := (C₊).cover x
  exact I.continuousAt_positiveLength n (x := x) hi hu

theorem gradeSection_adapted_iff (U : Set D.Z.ratPt) (u : (HolSheaf Ω).Rawˣ)
    (c : Ω → 𝓘) (hc : ∀ x, x.val ∈ (c x).domain) :
    Adapted Δ U (fun x : Ω ↦ tensorHodgeNorm ((c x).patch.flag x.val)
      ((c x).gradeSection n (hc x) u.val)) ↔
      Adapted Δ U (MetricCocycle.length ((w) ^ n) u) := by
  simp only [ResolvedPluckerChart.gradeSection_length]
  exact Iff.rfl

theorem graphSection_adapted_iff (U : Set D.Z.ratPt) (u : (HolSheaf Ω).Rawˣ)
    (c : Ω → 𝓘) (hc : ∀ x, x.val ∈ (c x).domain) :
    Adapted Δ U (fun x : Ω ↦ tensorHodgeNorm ((c x).patch.flag x.val)
      ((c x).normalizedGraph n u.val x)) ↔
      Adapted Δ U (MetricCocycle.length ((w) ^ n) u) := by
  have e : (fun x : Ω ↦ tensorHodgeNorm ((c x).patch.flag x.val)
      ((c x).normalizedGraph n u.val x)) = MetricCocycle.length ((w) ^ n) u :=
    funext fun x ↦ (c x).normalizedGraph_length_unit n (hc x) u
  rw [e]

end SelectedFrame.Restriction
end Positive.Active
end
