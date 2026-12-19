import DengGraphMetric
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

/-! # The horizontal Levi form of the positive-step line

We use a fixed graph chart, not a varying centre for the metric. The
constant removed from the log determinant disappears in the four-point
quotient. The inverse length is bounded even on the whole open graph hood.
-/
namespace Higgs.Plucker
open Q478.Twelve.CentralPolarization Q478.Twelve.PolarizedDifferential
open Metric InnerProductSpace
variable {V E : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Model V} {B : Flag M}
    {F : E → Flag M} {x : E}

private theorem levi_shift {f g : ℂ → ℝ} {a : ℝ}
    (h : ∀ᶠ t in 𝓝 (0 : ℂ), f t = g t + a) :
    leviQuotient f =ᶠ[𝓝[≠] 0] leviQuotient g := by
  have ht : Tendsto (fun t : ℂ ↦ t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hi := ht.const_mul Complex.I
  rw [mul_zero] at hi
  have hm := ht.neg
  have hn := hi.neg
  rw [neg_zero] at hm hn
  filter_upwards [ht.eventually h, hm.eventually h, hi.eventually h, hn.eventually h]
    with t h₁ h₂ h₃ h₄
  simp only [leviQuotient, h₁, h₂, h₃, h₄, h.self_of_nhds]
  ring

theorem tailMetric_levi (hl : M.lo ≤ M.hi) (hf : Horizontal (fun y ↦ (F y).fil) x)
    (hb : F x ∈ B.hood) (u : E) :
    ∃ a : ℝ, 0 ≤ a ∧ (a = 0 ↔ u ∈ invisible (fun y ↦ (F y).fil) x) ∧
      Tendsto (leviQuotient (fun t : ℂ ↦ -Real.log (tailMetric B (F (x + t • u)))))
        (𝓝[≠] 0) (𝓝 a) := by
  obtain ⟨a,ha,hker,hq⟩ := graphPotential_levi_nonneg hf hb u
  refine ⟨a,ha,hker,hq.congr' (levi_shift (a := Real.log (tailMetric B B)) ?_)⟩
  have hd : Tendsto (fun t : ℂ ↦ x + t • u) (𝓝 0) (𝓝 x) := by
    have hc : Continuous (fun t : ℂ ↦ x + t • u) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa only [zero_smul, add_zero] using hc.tendsto 0
  have ht := hf.continuousAt.tendsto.comp hd
  have he : ∀ᶠ t in 𝓝 (0 : ℂ), F (x + t • u) ∈ B.hood := by
    change ∀ᶠ t in 𝓝 (0 : ℂ), ∀ p ∈ M.steps, dist ((F (x + t • u)).P p) (B.P p) < 1
    apply (eventually_all_finset _).mpr
    intro p hp
    exact (((Flag.continuous_P p).continuousAt.tendsto.comp ht).dist
      tendsto_const_nhds).eventually (gt_mem_nhds (hb p hp))
  exact he.mono fun _ ht' ↦ graphPotential_eq_log_tail hl ht'

theorem inv_tailMetric_bounded (hl : M.lo ≤ M.hi) (B : Flag M) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q ∈ B.hood, (tailMetric B Q)⁻¹ ≤ C := by
  obtain ⟨C,hC,h⟩ := inv_pluckerMetric_bounded B
  have h0 := norm_pos_iff.mpr (graphGram_det_ne B.mem_hood M.lo)
  refine ⟨_ * C, mul_pos h0 hC, fun Q hQ ↦ ?_⟩
  have hd := mul_le_mul_of_nonneg_left (h Q hQ) h0.le
  rw [pluckerMetric_split hl hQ, mul_inv, ← mul_assoc, mul_inv_cancel₀ h0.ne', one_mul] at hd
  exact hd

variable {f : ℂ → Flag M} {z : ℂ}

theorem continuousAt_tailMetric (hf : Horizontal (fun y ↦ (f y).fil) z) (hb : f z ∈ B.hood) :
    ContinuousAt (fun w ↦ tailMetric B (f w)) z := by
  unfold tailMetric
  apply ContinuousAt.norm
  apply tendsto_finsetProd
  intro p _
  let u (i : Fin (stepRank B p)) (T : Op V) := T (finBasis ℂ (B.fil p) i : V)
  have hu (i) : Continuous (u i) := continuous_id.clm_apply continuous_const
  have hm : Continuous (fun T : Op V ↦ Matrix.of fun i j ↦ M.h (u i T) (u j T)) :=
    continuous_matrix fun i j ↦ M.continuous_h (hu i) (hu j)
  exact (hm.matrix_det.tendsto _).comp (hf.analyticAt_graph hb p).continuousAt.tendsto

theorem discLevi_tailMetric (hl : M.lo ≤ M.hi) (hf : Horizontal (fun y ↦ (f y).fil) z)
    (hb : f z ∈ B.hood) : DiscLevi (fun w ↦ -Real.log (tailMetric B (f w))) z := by
  obtain ⟨a,ha,_,hq⟩ := tailMetric_levi hl hf hb 1
  simp only [smul_eq_mul, mul_one] at hq
  exact ⟨a,ha,hq⟩

theorem tailMetric_punctured_compare (hl : M.lo ≤ M.hi) {r : ℝ} {g : ℂ → ℝ} (hr : 0 < r)
    (hf : ∀ w ∈ closedBall (0 : ℂ) r, w ≠ 0 → Horizontal (fun y ↦ (f y).fil) w)
    (hb : ∀ w ∈ closedBall (0 : ℂ) r, w ≠ 0 → f w ∈ B.hood)
    (hg : ContinuousOn g (closedBall (0 : ℂ) r)) (hh : HarmonicOnNhd g (ball (0 : ℂ) r))
    (he : ∀ w ∈ sphere (0 : ℂ) r, -Real.log (tailMetric B (f w)) ≤ g w)
    (hz : z ∈ closedBall (0 : ℂ) r) (hn : z ≠ 0) : -Real.log (tailMetric B (f z)) ≤ g z := by
  obtain ⟨C,hC,h⟩ := inv_tailMetric_bounded hl B
  have h0 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), f w ∈ B.hood := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ hr)]
      with w hw hw' using hb w hw' hw
  refine discLevi_punctured_compare (f := fun w ↦ -Real.log (tailMetric B (f w))) hr
    ?_ ?_ (log_barrier_of_slow_inv (h0.mono fun _ hw ↦ tailMetric_pos hw) ?_) hg hh he hz hn
  · exact fun w hw hw' ↦ ((continuousAt_tailMetric (hf w hw hw') (hb w hw hw')).log
      (tailMetric_pos (hb w hw hw')).ne').neg
  · exact fun w hw hw' ↦ discLevi_tailMetric hl (hf w (ball_subset_closedBall hw) hw')
      (hb w (ball_subset_closedBall hw) hw')
  · intro η hη
    refine ⟨C,hC,?_⟩
    filter_upwards [h0, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds (0 : ℂ) one_pos)] with w hw hn hs
    rw [mem_closedBall, dist_zero_right] at hs
    exact (h _ hw).trans (le_mul_of_one_le_right hC.le
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (norm_pos_iff.mpr hn) hs (neg_nonpos.mpr hη.le)))

#print axioms tailMetric_levi
#print axioms tailMetric_punctured_compare
end Higgs.Plucker
end Positive.Active
end
