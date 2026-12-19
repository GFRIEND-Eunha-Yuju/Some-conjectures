import GenusAllRank40

/-! # Complementary homogeneous rows for successive gauged steps

The upper rows are kept fixed. Bounded lifts of each of their right hand
sides have cluster points in the limiting span of the lower step. Thus the
upper rows are still onto there, and imposing them costs their full rank.
This argument does not require a splitting of either step by characters.
-/
noncomputable section
open Filter Topology Metric Module
set_option autoImplicit false

namespace Positive.Active.Higgs.Plucker.Transverse
variable {ι : Type*} {l : Filter ι} {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [FiniteDimensional ℂ B] {E F : ι → Submodule ℂ B} {d b : ℕ}

/-- Rank-nullity for the restriction to a subspace, stated in the ambient space. -/
theorem rank_map_add_rank_inf_ker {D : Type} [AddCommGroup D] [Module ℂ D]
    (R : B →ₗ[ℂ] D) (U : Submodule ℂ B) :
    finrank ℂ (U.map R) + finrank ℂ (U ⊓ LinearMap.ker R : Submodule ℂ B) = finrank ℂ U := by
  have h := (R.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have e := (Submodule.equivMapOfInjective U.subtype U.subtype_injective
    ((LinearMap.ker R).comap U.subtype)).finrank_eq
  rw [Submodule.map_comap_subtype] at e
  rwa [e] at h

/-- A dimension-sized readout with no kernel has arbitrary right hand sides. -/
theorem bijective_rows {U : Submodule ℂ B} {R : B →ₗ[ℂ] (Fin b → ℂ)}
    (hr : finrank ℂ U = b) (hi : ∀ v ∈ U, R v = 0 → v = 0) :
    Function.Bijective (R.domRestrict U) := by
  have hinj : Function.Injective (R.domRestrict U) := by
    apply LinearMap.ker_eq_bot.mp
    exact LinearMap.ker_eq_bot'.mpr fun v hv ↦ Subtype.ext (hi v v.property hv)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show finrank ℂ U = finrank ℂ (Fin b → ℂ) by rw [finrank_pi, Fintype.card_fin, hr])).mp hinj⟩

/-- Bounded lifts on the smaller step give surjectivity even on the limit.
Only one right hand side at a time is needed; the cluster points may come
from different subfilters. -/
theorem map_limitSpan_eq_top_of_rows [l.NeBot] (R : B →ₗ[ℂ] (Fin b → ℂ)) {C : ℝ}
    (h : ∀ᶠ t in l, F t ≤ E t ∧ finrank ℂ (F t) = b ∧
      ∀ v ∈ F t, ‖v‖ ≤ C * ‖R v‖) :
    (limitSpan l E).map R = ⊤ := by
  classical
  let := FiniteDimensional.proper ℂ B
  apply top_unique
  intro y _
  let P (t : ι) := F t ≤ E t ∧ finrank ℂ (F t) = b ∧ ∀ v ∈ F t, ‖v‖ ≤ C * ‖R v‖
  have lift (t : ι) (ht : P t) : ∃ v ∈ E t, R v = y ∧ ‖v‖ ≤ C * ‖y‖ := by
    have hi (v) (hv : v ∈ F t) (hz : R v = 0) : v = 0 := by
      have h' := ht.2.2 v hv
      rw [hz, norm_zero, mul_zero] at h'
      exact norm_le_zero_iff.mp h'
    obtain ⟨v,hv⟩ := (bijective_rows ht.2.1 hi).2 y
    change R v.val = y at hv
    exact ⟨v, ht.1 v.property, hv, hv ▸ ht.2.2 v v.property⟩
  let w (t : ι) := if ht : P t then (lift t ht).choose else 0
  have hw : ∀ᶠ t in l, w t ∈ E t ∧ R (w t) = y ∧ ‖w t‖ ≤ C * ‖y‖ := by
    filter_upwards [h] with t ht
    rw [show w t = _ from dite_eq_left (show P t from ht)]
    exact (lift t ht).choose_spec
  have hc : ∃ᶠ v in map w l, v ∈ closedBall (0 : B) (C * ‖y‖) := by
    apply frequently_map.mpr
    exact (hw.mono fun t ht ↦ by rw [mem_closedBall, dist_zero_right]; exact ht.2.2).frequently
  obtain ⟨x,_,hx⟩ := (isCompact_closedBall _ _).exists_clusterPt_of_frequently hc
  have hcl := mapClusterPt_iff_frequently.mp (show MapClusterPt x l w from hx)
  refine ⟨x,Submodule.subset_span ?_,?_⟩
  · intro s hs
    exact ((hcl s hs).and_eventually hw).mono fun t ht ↦ ⟨w t,ht.1,ht.2.1⟩
  · by_contra hne
    obtain ⟨t,ht,ht'⟩ := ((hcl {v | R v ≠ y}
      (R.continuous_of_finiteDimensional.continuousAt.eventually_ne hne)).and_eventually hw).exists
    exact ht ht'.2.1

/-- The upper rows cut the limiting span down by at least `b`, including
when the lower rank bound is non-strict or the filter is trivial. -/
theorem finrank_limitSpan_inf_ker_le (R : B →ₗ[ℂ] (Fin b → ℂ)) {C : ℝ}
    (he : finrank ℂ (limitSpan l E) ≤ d)
    (h : ∀ᶠ t in l, F t ≤ E t ∧ finrank ℂ (F t) = b ∧
      ∀ v ∈ F t, ‖v‖ ≤ C * ‖R v‖) :
    finrank ℂ (limitSpan l (fun t ↦ E t ⊓ LinearMap.ker R)) ≤ d - b := by
  by_cases hl : l.NeBot
  · have hr := rank_map_add_rank_inf_ker R (limitSpan l E)
    rw [map_limitSpan_eq_top_of_rows R h,finrank_top,finrank_pi,Fintype.card_fin] at hr
    have hle : limitSpan l (fun t ↦ E t ⊓ LinearMap.ker R) ≤ limitSpan l E ⊓ LinearMap.ker R := by
      refine le_inf (limitSpan_mono_eventually (Eventually.of_forall fun _ ↦ inf_le_left))
        (Submodule.span_le.mpr ?_)
      intro x hx
      apply LinearMap.mem_ker.mpr
      by_contra hn
      obtain ⟨_,w,hw,hw'⟩ := (hx {v | R v ≠ 0}
        (R.continuous_of_finiteDimensional.continuousAt.eventually_ne hn)).exists
      exact hw (LinearMap.mem_ker.mp hw'.2)
    exact (Submodule.finrank_mono hle).trans (by omega)
  · have hbot : ∀ᶠ t in l, E t ⊓ LinearMap.ker R = ⊥ := by
      rw [not_neBot.mp hl]; exact eventually_bot
    rw [limitSpan_eq_bot_of_eventually hbot,finrank_bot]
    exact Nat.zero_le _
end Positive.Active.Higgs.Plucker.Transverse

namespace Positive.Active.Higgs.Plucker.RankClumping
open GeneralSNC Transverse
variable {n : ℕ} {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [FiniteDimensional ℂ B] {T : Fin n → Module.End ℂ B}

/-- The empty list of rows covers rank zero, even for a zero-dimensional ambient space. -/
theorem block_rows_all (hc : ∀ j l, Commute (T j) (T l)) {d : ℕ}
    (hf : d ≤ finrank ℂ B) {ι : Type} {l : Filter ι} {U : ι → Submodule ℂ B}
    (hr : finrank ℂ (limitSpan l U) ≤ d) :
    ∃ (ψ : Fin d → Character T) (ℓ : ∀ j, block T (ψ j) →ₗ[ℂ] ℂ) (C : ℝ),
      0 < C ∧ ∀ᶠ t in l, ∀ v ∈ U t, ‖v‖ ≤ C * ‖blockReadout hc ψ ℓ v‖ := by
  by_cases hd : d = 0
  · subst d
    refine ⟨Fin.elim0,fun _ ↦ 0,?_⟩
    apply uniform_inverse
    intro v hv _
    rw [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hr)] at hv
    exact hv
  exact block_rows_le hc (Nat.pos_of_ne_zero hd) hf hr

end Positive.Active.Higgs.Plucker.RankClumping
end

/-! # Simultaneous estimates on the actual logarithmically corrected steps -/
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
set_option maxRecDepth 4096

/-- The logarithmic limiting rank bound also holds at the two endpoint ranks. -/
theorem corrected_limit_rank_all (p : ℤ) :
    finrank ℂ (limitSpan (𝓝[sncBox axes ρ] (0 : Cn n))
      (m.correctedStep (logPart m.commute m.character_unit axes) p)) ≤ m.rankAtCenter p := by
  by_cases hz : m.rankAtCenter p = 0
  · have hbot : ∀ᶠ t in 𝓝[sncBox axes ρ] (0 : Cn n),
        m.correctedStep (logPart m.commute m.character_unit axes) p t = ⊥ := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have he : (m.q (logBranch axes t)).fil p = ⊥ :=
        Submodule.finrank_eq_zero.mp ((m.rank_eq ht p).trans hz)
      rw [correctedStep,he,Submodule.map_bot]
    rw [limitSpan_eq_bot_of_eventually hbot,finrank_bot]
    exact Nat.zero_le _
  by_cases hf : m.rankAtCenter p < k
  · exact m.logarithmic_rank_arbitrary p
      (properRank_mem_steps (m.q (logCenter axes s)) p (Nat.pos_of_ne_zero hz) hf)
  exact (Submodule.finrank_le _).trans (by simpa [Cn] using le_of_not_gt hf)

/-- Keep any already chosen upper readout with a uniform inverse. The span of
all limiting vectors in its kernel has at most the actual graded dimension. -/
theorem corrected_kernel_limit_rank (p : ℤ) (R : Cn k →ₗ[ℂ] Cn (m.rankAtCenter (p+1)))
    {C : ℝ} (hR : ∀ᶠ t in 𝓝[sncBox axes ρ] (0 : Cn n),
      ∀ v ∈ m.correctedStep (logPart m.commute m.character_unit axes) (p+1) t,
        ‖v‖ ≤ C * ‖R v‖) :
    finrank ℂ (limitSpan (𝓝[sncBox axes ρ] (0 : Cn n)) (fun t ↦
      m.correctedStep (logPart m.commute m.character_unit axes) p t ⊓ LinearMap.ker R)) ≤
      m.rankAtCenter p - m.rankAtCenter (p+1) := by
  let g := logPart m.commute m.character_unit axes
  apply finrank_limitSpan_inf_ker_le (F := m.correctedStep g (p+1)) (C := C) R
    (m.corrected_limit_rank_all p)
  filter_upwards [self_mem_nhdsWithin,hR] with t ht htR
  refine ⟨Submodule.map_mono ((m.q (logBranch axes t)).pos.anti (show p ≤ p+1 by omega)),?_,htR⟩
  exact ((g t).symm.finrank_map_eq _).trans (m.rank_eq ht (p+1))

/-- Complement an externally fixed upper readout. Only the new rows have
imposed character labels; the input readout need not be homogeneous. -/
theorem complementary_rows (p : ℤ) (R : Cn k →ₗ[ℂ] Cn (m.rankAtCenter (p+1)))
    {C : ℝ} (hR : ∀ᶠ t in 𝓝[sncBox axes ρ] (0 : Cn n),
      ∀ v ∈ m.correctedStep (logPart m.commute m.character_unit axes) (p+1) t,
        ‖v‖ ≤ C * ‖R v‖) :
    ∃ (χ : Fin (m.rankAtCenter p - m.rankAtCenter (p+1)) → Character m.transition)
      (f : ∀ j, GeneralSNC.block m.transition (χ j) →ₗ[ℂ] ℂ) (D : ℝ),
      0 < D ∧ ∀ᶠ t in 𝓝[sncBox axes ρ] (0 : Cn n),
        ∀ v ∈ m.correctedStep (logPart m.commute m.character_unit axes) p t ⊓ LinearMap.ker R,
          ‖v‖ ≤ D * ‖blockReadout m.commute χ f v‖ := by
  have hf : m.rankAtCenter p ≤ finrank ℂ (Cn k) := Submodule.finrank_le _
  exact block_rows_all m.commute ((Nat.sub_le _ _).trans hf) (m.corrected_kernel_limit_rank p R hR)

/-- Fixed single-character rows on the upper step and exactly the rank
difference of complementary single-character rows on its normalized slice
in the lower step. Both inverse bounds hold on the same punctured box germ. -/
theorem adapted_rows (p : ℤ) :
    ∃ (ψ : Fin (m.rankAtCenter (p+1)) → Character m.transition)
      (ℓ : ∀ j, GeneralSNC.block m.transition (ψ j) →ₗ[ℂ] ℂ)
      (χ : Fin (m.rankAtCenter p - m.rankAtCenter (p+1)) → Character m.transition)
      (f : ∀ j, GeneralSNC.block m.transition (χ j) →ₗ[ℂ] ℂ) (C D : ℝ),
      0 < C ∧ 0 < D ∧ ∀ᶠ t in 𝓝[sncBox axes ρ] (0 : Cn n),
        (∀ v ∈ m.correctedStep (logPart m.commute m.character_unit axes) (p+1) t,
          ‖v‖ ≤ C * ‖blockReadout m.commute ψ ℓ v‖) ∧
        (∀ v ∈ m.correctedStep (logPart m.commute m.character_unit axes) p t ⊓
            LinearMap.ker (blockReadout m.commute ψ ℓ),
          ‖v‖ ≤ D * ‖blockReadout m.commute χ f v‖) := by
  have hf : m.rankAtCenter (p+1) ≤ finrank ℂ (Cn k) := Submodule.finrank_le _
  obtain ⟨ψ,ℓ,C,hC,hR⟩ := block_rows_all m.commute hf (m.corrected_limit_rank_all (p+1))
  obtain ⟨χ,f,D,hD,hY⟩ := m.complementary_rows p (blockReadout m.commute ψ ℓ) hR
  exact ⟨ψ,ℓ,χ,f,C,D,hC,hD,hR.and hY⟩

end BoxMarking
end SelectedFrame.Restriction
end Positive.Active
end
