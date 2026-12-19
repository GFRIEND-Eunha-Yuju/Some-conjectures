import GenusBalanced40

/-! # A polar weight for a single marked Griffiths power

The boundary section absorbs the sub-polar reciprocal length. The opposite
estimate uses only slow growth of the length in the given marking.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
set_option autoImplicit false
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback
open Deng Deng.MetricCocycle OAI.NumberTheory.Transcendence.PeriodRelations.Picard
attribute [local instance] WindowCompletion.sm WindowCompletion.integral WindowCompletion.proj
  WindowCompletion.inc FinitePatch.ne FinitePatch.inc FinitePatch.onto FinitePatch.et
  FinitePatch.sm FinitePatch.qp FinitePatch.fin FinitePatch.irr FinitePatch.aff
  FinitePatch.smT FinitePatch.affT
open Deng.SmoothMetric
open OAI.NumberTheory.Transcendence.Analytic.Kahler
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open Scheme.IdealSheafData Analytic.Form Deng.SatSingular

namespace SelectedFrame.GriffithsPatch
open scoped TensorProduct
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate
open OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] discreteGL discreteGL_spec IsProjective.isProper
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    (W : WindowCompletion P.O)
variable {d : ℕ} {A : W.T.X.Line}
open private polar_weight relative_continuous from DengVolumeBridge
open private edge_equation ratioSq from DengBasePositive
open private good_frame from DengSatSingular
local notation "wt" => baseWeight h W

/-- One boundary twist gives a pole in every frame, with lower-bound coefficient
three independent of the degree and of the sub-polar exponent. -/
theorem BasePower.polar (ha : BasePower h W d A) :
    ∃ ρ, (∀ y : W.T.ratPt, y.val.support ∉ W.edge →
      Good (frames (W.T.holLine cxPt (boundaryLine W.edge * A))) ρ y) ∧
      ∀ y : W.T.ratPt, y.val.support ∈ W.edge → ∀ u,
        (frames (W.T.holLine cxPt (boundaryLine W.edge * A))).frame u y →
        Tendsto (fun z ↦ ρ z - lns (u z)) (away W.edge y) atBot ∧
        ∀ a : Equation W.edge y, ∃ C : ℝ, ∀ᶠ z in away W.edge y,
          3 * Real.log (a.radius z) - C ≤ ρ z - lns (u z) := by
  rw [mul_comm (boundaryLine W.edge) A, map_mul]
  obtain ⟨g, hg⟩ := ha
  obtain ⟨ρ, hi, eq, hpole⟩ := polar_weight h W hg
  let T := frames (W.T.holLine cxPt A * W.T.holLine cxPt (boundaryLine W.edge))
  obtain ⟨η, _, ψ, hψ⟩ := T.metric
  refine ⟨ρ, hi, fun y hy u hu ↦ ⟨?_, fun a ↦ ?_⟩⟩
  · have hc := relative_continuous hψ (good_frame hu)
    apply ((hpole ψ η hψ y hy).atBot_add (hc.tendsto.mono_left nhdsWithin_le_nhds)).congr
    intro z; exact sub_add_sub_cancel _ _ _
  · obtain ⟨U, e, v, ho, hyU, he, hv, had⟩ := hg y
    obtain ⟨b, t, ht, hb⟩ := edge_equation W.snc y
    obtain ⟨K, hK, hk⟩ := b.local_compare a
    -- The square costs one more log radius when the length grows at exponent 1/2.
    obtain ⟨C, hC, hc⟩ := (had y hyU hy a).1 (1/2) (by norm_num)
    let f := vals (e * t).val
    have hf : T.frame f y := ⟨e * t, (he y hyU).mul ht, rfl⟩
    let L := lns (f y) - lns (u y) - 1
    have hl : ∀ᶠ z in 𝓝 y, L < lns (f z) - lns (u z) :=
      ((good_frame hf).diff (good_frame hu)).tendsto.eventually_const_lt (sub_one_lt _)
    have hm : Filter.map (fun p : Off W.edge ↦ p.val) (punct W.edge y) = away W.edge y := by
      apply Filter.map_comap_of_mem
      exact mem_of_superset self_mem_nhdsWithin fun z hz ↦ ⟨⟨z, hz⟩, rfl⟩
    refine ⟨2 * Real.log K + 2 * Real.log C - L, ?_⟩
    rw [← hm, eventually_map]
    have hn := punct_nhds W.edge y
    have hd := punct_val W.edge y
    filter_upwards [hn.eventually (ho.eventually_mem hyU), hd.eventually (a.pos W.snc.isClosed),
      hd.eventually (b.pos W.snc.isClosed), hn.eventually hk, hc, hn.eventually hl]
      with p hp ha' hb' hk' hc' hl'
    have hlen : 0 < MetricCocycle.length (wt ^ d) v p :=
      mul_pos (norm_pos_iff.mpr (vals_ne v p)) (pow_pos (baseWeight_pos h W p) d)
    -- In the product frame the ratio is exactly the squared radius over squared length.
    have hr : ratioSq W.edge g (wt ^ d) (fun z ↦ lns (f z)) p =
        (b.radius p.val / MetricCocycle.length (wt ^ d) v p) ^ 2 := by
      have hne := pow_pos (norm_pos_iff.mpr (vals_ne (e * t) p.val)) 2
      rw [ratioSq, lns, Real.exp_neg, Real.exp_log hne, ← div_eq_mul_inv, ← div_pow,
        hb, MetricCocycle.length, (hv p hp).2, norm_mul]
      simp only [Units.val_mul, map_mul, Pi.mul_apply, norm_mul, div_eq_mul_inv, mul_inv]
      ring
    have hlog := eq (fun z ↦ lns (f z)) p
    rw [hr, Real.log_pow, Real.log_div hb'.ne' hlen.ne', Nat.cast_ofNat] at hlog
    have hlen' := Real.log_le_log hlen hc'
    rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos ha' _).ne', Real.log_rpow ha'] at hlen'
    have hrad := Real.log_le_log ha' hk'
    rw [Real.log_mul hK.ne' hb'.ne'] at hrad
    linarith only [hlog, hlen', hrad, hl']

#print axioms BasePower.polar
end SelectedFrame.GriffithsPatch
end Positive.Active
