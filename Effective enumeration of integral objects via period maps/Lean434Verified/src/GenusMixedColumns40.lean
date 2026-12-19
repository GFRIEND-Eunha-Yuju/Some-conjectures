import GenusMixedBasis40
import GenusInterpolate40
import GenusTensorMargin40
/-! # Holomorphic mixed quotient bases adapted to fixed spectral rows -/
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

/-- Shrinking the radius makes the whole punctured box satisfy a germ condition. -/
theorem shrink_snc_property {p : Cn n → Prop} (hρ : 0 < ρ)
    (hp : ∀ᶠ t in 𝓝[sncBox axes ρ] (0 : Cn n), p t) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ρ ∧ ∀ t ∈ sncBox axes δ, p t := by
  rw [eventually_nhdsWithin_iff] at hp
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp hp
  have hδ := lt_min hρ hε
  refine ⟨min ρ ε,hδ,min_le_left _ _,?_⟩
  intro t ht
  have hnorm : ‖t‖ < min ρ ε := (pi_norm_lt_iff hδ).mpr fun i ↦ (ht i).1
  exact h (by rw [dist_zero_right]; exact hnorm.trans_le (min_le_right _ _))
    (fun i ↦ ⟨(ht i).1.trans_le (min_le_left _ _),(ht i).2⟩)

local notation "len" => fun p ↦ m.rankAtCenter p - m.rankAtCenter (p+1)

/-- A single holomorphic basis on a smaller box. A pair of readouts that
separates the two steps determines it uniquely on the FULL complement. -/
theorem mixed_columns_of_rows (p : ℤ) (R : Cn k →ₗ[ℂ] Cn (m.rankAtCenter (p+1)))
    (Y : Cn k →ₗ[ℂ] Cn (len p))
    (hi : ∀ᶠ t in 𝓝[sncBox axes ρ] (0 : Cn n),
      (∀ v ∈ m.gauged (p+1) t, R v = 0 → v = 0) ∧
      (∀ v ∈ m.gauged p t, R v = 0 → Y v = 0 → v = 0)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ρ ∧ ∃ X : m.QuotColumns δ p (len p),
      ∀ t ∈ sncBox axes δ, ∀ j, R (X.v j t) = 0 ∧ Y (X.v j t) = Pi.single j 1 := by
  obtain ⟨δ,hδ,hle,hi'⟩ := shrink_snc_property (m.hs.trans m.hsρ) hi
  have sub (t : Cn n) (ht : t ∈ sncBox axes δ) : t ∈ sncBox axes ρ :=
    fun i ↦ ⟨(ht i).1.trans_le hle,(ht i).2⟩
  have hbd : m.rankAtCenter (p+1) ≤ m.rankAtCenter p :=
    Submodule.finrank_mono ((m.q (logCenter axes s)).pos.anti (show p ≤ p+1 by omega))
  have pick (j : Fin (len p)) (t : Cn n) (ht : t ∈ sncBox axes δ) :
      ∃ v ∈ m.gauged p t, R v = 0 ∧ Y v = Pi.single j 1 := by
    obtain ⟨f,_,hf⟩ := interpolate_pair R Y (m.hasColumns_fullGauge p (sub t ht)) hbd
      (hi' t ht).2 (Pi.single j 1)
    exact ⟨f t,hf.self_of_nhds⟩
  let v (j : Fin (len p)) (t : Cn n) := if ht : t ∈ sncBox axes δ then (pick j t ht).choose else 0
  have hv (t : Cn n) (ht : t ∈ sncBox axes δ) (j : Fin (len p)) :
      v j t ∈ m.gauged p t ∧ R (v j t) = 0 ∧ Y (v j t) = Pi.single j 1 := by
    unfold v; rw [dite_eq_left ht]; exact (pick j t ht).choose_spec
  have hb (t : Cn n) (ht : t ∈ sncBox axes δ) :=
    pair_quotient_basis R Y (fun j ↦ v j t) (m.gauged_anti t (show p ≤ p+1 by omega))
      (m.gauged_rank _ (sub t ht)) (hi' t ht).1 (hi' t ht).2 (hv t ht)
  have hhol (t : Cn n) (ht : t ∈ sncBox axes δ) (j : Fin (len p)) : AnalyticAt ℂ (v j) t := by
    apply analytic_pair R Y (m.hasColumns_fullGauge p (sub t ht)) hbd (Pi.single j 1)
    filter_upwards [(sncBox_open axes).eventually_mem ht] with y hy
    exact ⟨(hi' y hy).2,hv y hy j⟩
  exact ⟨δ,hδ,hle,⟨v,hhol,fun t ht j ↦ (hv t ht j).1,
    fun t ht ↦ (hb t ht).1,fun t ht ↦ (hb t ht).2⟩,fun t ht j ↦ (hv t ht j).2⟩

end BoxMarking
end SelectedFrame.Restriction
end Positive.Active
end
