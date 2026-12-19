import GenusMixedColumns40
import GenusActiveFree40
/-! # Real-weight quotient bases with active logarithmic losses -/
noncomputable section
open Filter Topology Metric Module AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open scoped Classical TensorProduct
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open PathGeneration HodgeAdapter TransverseOrders PolyDisc Deng
open Bridge434.Cech Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open OrderComparison Resolved PathGeneration.LocalSystem TransportAdapter
open BoundaryDetection LogPullback
namespace SelectedFrame.Restriction
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate Higgs.Plucker.Unipotent Higgs.Plucker.GeneralSNC
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 850000
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    {k : ℕ} (a : Cn k ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀))
open Higgs.Plucker.Transverse Higgs.Plucker.RankDisk Higgs.Plucker.RankCross Higgs.Plucker.BaseGauge
namespace BoxMarking
variable {r h a} {n : ℕ} {i : Fin n} {axes : Finset (Fin n)} {ρ s : ℝ} {φ : Cn n → P.O.ratPt}
    (m : r.BoxMarking h a φ axes ρ s)
open Higgs.Plucker.RankArbitrary
open scoped InnerProductSpace
attribute [local instance] charsFintype

open Higgs.Plucker.RankClumping
open private properRank_mem_steps from DengGradedFrame
open private reweight component_reweight blockReadout_reweight from DengLimitRank
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2800000
local notation "len" => fun p ↦ m.rankAtCenter p - m.rankAtCenter (p+1)

/-- The dual rows, rather than the generally mixed holomorphic columns, have
single characters. The same columns control both sides of the metric, and
only the non-omitted axes are needed in the logarithms. -/
theorem mixed_metric (p : ℤ) {O : Finset (Fin n)} (sub : O ⊆ axes)
    (hid : ∀ i ∈ O, m.transition i = 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ρ ∧ ∃ (X : m.QuotColumns δ p (len p))
      (χ : Fin (len p) → Character m.transition) (K : ℝ) (d : ℕ),
      0 < K ∧ ∀ᶠ t in 𝓝[sncBox axes ρ] (0 : Cn n),
        let Q := m.q (logBranch axes t)
        let e := fun j ↦ Q.Q p (m.gaugeAt (logBranch axes t) (X.v j t))
        (∀ i, e i ∈ Q.grade p) ∧
        (∀ i, hodgeNorm Q (e i) ≤ K * logs (axes \ O) t ^ d * mass axes (χ i).val t) ∧
        ∀ (u : Cn (len p)) j, mass axes (χ j).val t * ‖u j‖ ≤
          K * logs (axes \ O) t ^ d * hodgeNorm Q (∑ i, u i • e i) := by
  obtain ⟨ψ,ℓ,χ,f,C,D,hC,hD,hrows⟩ := m.adapted_rows p
  let R := blockReadout m.commute ψ ℓ
  let Y := blockReadout m.commute χ f
  let R' := R.toContinuousLinearMap
  let Y' := Y.toContinuousLinearMap
  let G₀ := logPart m.commute m.character_unit axes
  let S := reweight m.commute m.character_unit axes
  have hz (t : Cn n) (v : Cn k) (hv : R v = 0) : R (S t v) = 0 := by
    funext j
    rw [show R (S t v) j = _ from blockReadout_reweight m.commute m.character_unit ψ ℓ t v j,
      show blockReadout m.commute ψ ℓ v = 0 from hv,Pi.zero_apply,mul_zero]
  have hy (t : Cn n) (v : Cn k) (j : Fin (len p)) :
      Y (S t v) j = scalar axes (χ j).val (logBranch axes t) * Y v j :=
    blockReadout_reweight m.commute m.character_unit χ f t v j
  have hstep (q : ℤ) (t : Cn n) (v : Cn k) (hv : v ∈ m.gauged q t) :
      S t v ∈ m.correctedStep G₀ q t :=
    ⟨m.gaugeAt (logBranch axes t) v,(m.mem_gauged _ _).mp hv,rfl⟩
  have hi : ∀ᶠ t in 𝓝[sncBox axes ρ] (0 : Cn n),
      (∀ v ∈ m.gauged (p+1) t, R v = 0 → v = 0) ∧
      (∀ v ∈ m.gauged p t, R v = 0 → Y v = 0 → v = 0) := by
    filter_upwards [hrows] with t ht
    constructor
    · intro v hv hv₀
      have h : ‖S t v‖ ≤ C * ‖R (S t v)‖ := ht.1 _ (hstep _ _ _ hv)
      rw [hz t v hv₀,norm_zero,mul_zero] at h
      exact (S t).map_eq_zero_iff.mp (norm_le_zero_iff.mp h)
    · intro v hv hv₀ hv₁
      have h : ‖S t v‖ ≤ D * ‖Y (S t v)‖ := ht.2 _ ⟨hstep _ _ _ hv,hz t v hv₀⟩
      have e : Y (S t v) = 0 := by funext j; rw [hy,hv₁,Pi.zero_apply,mul_zero]
      rw [e,norm_zero,mul_zero] at h
      exact (S t).map_eq_zero_iff.mp (norm_le_zero_iff.mp h)
  obtain ⟨δ,hδ,hle,X,hX⟩ := m.mixed_columns_of_rows p R Y hi
  obtain ⟨L,d,hL,hlogs⟩ := m.active_hodge_logs sub hid
  let K := L * D + ‖Y'‖ * ((1 + C * ‖R'‖) * L)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨δ,hδ,hle,X,χ,K,d,hK,?_⟩
  have hnear : ∀ᶠ t in 𝓝[sncBox axes ρ] (0 : Cn n), t ∈ sncBox axes δ := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : Cn n) hδ)] with t ht hb
    rw [Metric.mem_ball,dist_zero_right] at hb
    exact fun i ↦ ⟨(pi_norm_lt_iff hδ).mp hb i,(ht i).2⟩
  filter_upwards [self_mem_nhdsWithin,hnear,hrows,hlogs] with t ht hδt hr hd
  let Q := m.q (logBranch axes t)
  let g := m.gaugeAt (logBranch axes t)
  let b := logs (axes \ O) t ^ d
  have hb : 0 ≤ b := pow_nonneg (zero_le_one.trans (one_le_logs _ _)) _
  have hs (j : Fin (len p)) : ‖scalar axes (χ j).val (logBranch axes t)‖ = mass axes (χ j).val t :=
    scalar_norm _ (fun i hi ↦ (ht i).2 hi)
  refine ⟨fun _ ↦ Q.Q_mem p _,?_,?_⟩
  · intro i
    let v := X.v i t
    have h : ‖S t v‖ ≤ D * ‖Y (S t v)‖ := hr.2 _ ⟨hstep _ _ _ (X.mem t hδt i),hz _ _ (hX t hδt i).1⟩
    have he : ‖Y (S t v)‖ ≤ mass axes (χ i).val t := by
      apply (pi_norm_le_iff_of_nonneg (mass_nonneg _ _ _)).mpr
      intro j
      rw [hy,show Y v = _ from (hX t hδt i).2,Pi.single_apply]
      split_ifs with hji
      · subst j; rw [mul_one,hs]
      · rw [mul_zero,norm_zero]; exact mass_nonneg _ _ _
    have hu := (hd (S t v)).1
    change hodgeNorm Q (G₀ t ((G₀ t).symm (g v))) ≤ L * b * ‖S t v‖ at hu
    rw [LinearEquiv.apply_symm_apply] at hu
    calc
      _ ≤ hodgeNorm Q (g v) := hodgeNorm_projection Q p (g v)
      _ ≤ L * b * (D * mass axes (χ i).val t) := hu.trans (mul_le_mul_of_nonneg_left
        (h.trans (mul_le_mul_of_nonneg_left he hD.le)) (mul_nonneg hL.le hb))
      _ = L * D * b * mass axes (χ i).val t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show L * D ≤ K from le_add_of_nonneg_right (by positivity)) hb) (mass_nonneg _ _ _)
  · intro u j
    let v := ∑ i, u i • X.v i t
    have hv : v ∈ m.gauged p t := Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (X.mem t hδt i)
    have hv₀ : R v = 0 := by
      unfold v; rw [map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul,(hX t hδt i).1,smul_zero]
    have hv₁ : Y v = u := pair_expansion Y (fun i ↦ X.v i t) (fun i ↦ (hX t hδt i).2) u
    let z := Q.Q p (g v)
    let w := g.symm z
    have hgr : z ∈ Q.grade p := Q.Q_mem p _
    have hw : v-w ∈ m.gauged (p+1) t := by
      apply (m.mem_gauged (p+1) _).mpr
      change g (v-w) ∈ Q.fil (p+1)
      rw [map_sub,show g w = z from g.apply_symm_apply _]
      apply (projected_eq_iff Q ((m.mem_gauged p _).mp hv) hgr.1).mp
      rw [Q_on_grade Q _ hgr,ite_eq_left rfl]
    have hw' : ‖S t w‖ ≤ L * b * hodgeNorm Q z := by
      have e := (hd ((G₀ t).symm z)).2
      change ‖(G₀ t).symm z‖ ≤ _ * hodgeNorm Q (G₀ t ((G₀ t).symm z)) at e
      rw [LinearEquiv.apply_symm_apply] at e
      change ‖(G₀ t).symm (g (g.symm z))‖ ≤ _
      rwa [LinearEquiv.apply_symm_apply]
    have hsub : ‖S t (v-w)‖ ≤ C * ‖R (S t (v-w))‖ := hr.1 _ (hstep _ _ _ hw)
    rw [map_sub,map_sub,hz _ _ hv₀,zero_sub,norm_neg] at hsub
    have hs' : ‖S t v‖ ≤ (1+C*‖R'‖)*L * b * hodgeNorm Q z := by
      calc
        _ ≤ ‖S t v-S t w‖ + ‖S t w‖ := norm_le_norm_sub_add _ _
        _ ≤ C * (‖R'‖ * ‖S t w‖) + ‖S t w‖ := add_le_add_left
          (hsub.trans (mul_le_mul_of_nonneg_left (R'.le_opNorm _) hC.le)) _
        _ = (1+C*‖R'‖) * ‖S t w‖ := by ring
        _ ≤ (1+C*‖R'‖) * (L * b * hodgeNorm Q z) :=
          mul_le_mul_of_nonneg_left hw' (by positivity)
        _ = _ := by ring
    have he : z = ∑ i, u i • Q.Q p (g (X.v i t)) := by simp only [z,v,map_sum,map_smul]
    calc
      _ = ‖Y (S t v) j‖ := by rw [hy,hv₁,norm_mul,hs]
      _ ≤ ‖Y (S t v)‖ := norm_le_pi_norm _ _
      _ ≤ ‖Y'‖ * ((1+C*‖R'‖)*L * b * hodgeNorm Q z) := (Y'.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hs' (norm_nonneg _))
      _ = ‖Y'‖ * ((1+C*‖R'‖)*L) * b * hodgeNorm Q z := by ring
      _ ≤ K * b * hodgeNorm Q z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (mul_nonneg hL.le hD.le)) hb) (Real.sqrt_nonneg _)
      _ = _ := by rw [he]

end BoxMarking
end SelectedFrame.Restriction
end Positive.Active
end
