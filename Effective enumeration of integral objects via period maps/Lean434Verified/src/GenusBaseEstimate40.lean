import GenusBlock40
import GenusClump40
import GenusRows40
import GenusSlice40
/-! # Logarithmic rank and real growth on the original base -/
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
open Higgs.Plucker.RankMixed (cover monoFactor)
open private root cover_root root_tendsto from DengRankMixed

/-- At any proper positive rank choose the rows on the modified cover. Use
the same rows at every point of the original box. Their inverse is controlled
on separate normal discs with precisely the poles allowed by `gap`. -/
theorem normal_blocks_arbitrary : m.NormalBlockReadouts := by
  intro d hd h0 hf
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨D,c,ho,hlim⟩ := m.ordered_clumped_limit p
  obtain ⟨ψ,ℓ,C,hC,hb⟩ := block_rows m.commute h0 hf hlim
  refine ⟨p,ψ,ℓ,rfl,?_⟩
  let U := m.correctedStep (logPart m.commute m.character_unit axes) p
  let E := m.gauged p
  let R := blockReadout m.commute ψ ℓ
  have he (t : Cn n) : ∀ v ∈ U t, ∃ w ∈ E t, ∀ χ : Character m.transition,
      component m.commute χ v = scalar axes χ.val (logBranch axes t) • component m.commute χ w := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,fun χ ↦ component_untwist m.commute m.character_unit axes χ t x⟩
  let g (χ : Character m.transition) (t : Cn n) := ‖scalar axes χ.val (logBranch axes t)‖
  let b₀ (χ : Character m.transition) (t : Cn n) := ‖monoFactor axes (c.ord χ) (root axes D t)‖
  have hboth : ∀ᶠ t in 𝓝[regularAxes axes] (0 : Cn n),
      (∀ v ∈ U t, R v = 0 → v = 0) ∧ ∀ (j : Fin (m.rankAtCenter p)) (χ : Character m.transition),
        ∀ v ∈ U t, R v = Pi.basisFun ℂ (Fin (m.rankAtCenter p)) j →
          ‖component m.commute χ v‖ ≤ (g χ t / b₀ χ t) * (b₀ (ψ j) t / g (ψ j) t) *
            (‖component m.commute χ‖ * C) := by
    have hρ := m.hs.trans m.hsρ
    rw [← snc_nhds_eq_regular axes hρ]
    have hr := root_tendsto axes c.pos hρ
    filter_upwards [self_mem_nhdsWithin,hr.eventually self_mem_nhdsWithin,hr.eventually hb]
      with t ht hy hL
    apply transfer_inverse m.commute c ψ ℓ hy (he t) hC
    unfold upstairs at hL
    rw [cover_root c.pos ht] at hL
    exact hL
  refine ⟨hboth.mono fun _ h ↦ h.1,?_⟩
  filter_upwards [self_mem_nhdsWithin,eventually_normal_slices hboth] with t ht ha i hi j χ δ hδ
  have hd := (slice_decay c ho χ (ψ j) ht hi).mul_const (‖component m.commute χ‖ * C)
  rw [zero_mul] at hd
  filter_upwards [ha i hi, hd.eventually (gt_mem_nhds hδ)] with z hz hz' v hv hv'
  refine (mul_le_mul_of_nonneg_left (hz.2 j χ v hv hv') (Real.rpow_nonneg (norm_nonneg _) _)).trans ?_
  rw [← mul_assoc,← mul_assoc _ (g χ _ / _) _]
  exact le_of_lt hz'

/-- Limiting rank in the moderate logarithmic gauge, not the full gauge. -/
theorem logarithmic_rank_arbitrary : m.LimitRank (logPart m.commute m.character_unit axes) :=
  m.limitRank_logPart_of_normalBlockReadouts m.normal_blocks_arbitrary
end BoxMarking

open GriffithsPatch
attribute [local instance] WindowCompletion.sm WindowCompletion.integral WindowCompletion.proj
  WindowCompletion.inc FinitePatch.ne FinitePatch.onto FinitePatch.qp FinitePatch.fin FinitePatch.irr
  FinitePatch.aff FinitePatch.smT FinitePatch.affT
variable (W : WindowCompletion P.O)
include r in
/-- The downstairs growth estimate needs neither unipotent meridians nor a
rationality assumption, and works at all boundary crossings. -/
theorem baseEstimate_arbitrary : BaseEstimate h W := by
  let E := ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀
  let a₀ : Cn (finrank ℂ E) ≃ₗ[ℂ] E := (finBasis ℂ E).equivFun.symm
  apply r.baseEstimate_of_logPartLimitRank h a₀ W
  intro y _
  obtain ⟨D⟩ := BaseBox.exists_box W y
  obtain ⟨m⟩ := r.boxMarking_nonempty h a₀ D.hol (half_pos D.pos) (half_lt_self D.pos)
  exact ⟨D,_,m,m.logarithmic_rank_arbitrary⟩

#print axioms BoxMarking.normal_blocks_arbitrary
#print axioms BoxMarking.logarithmic_rank_arbitrary
#print axioms baseEstimate_arbitrary
end SelectedFrame.Restriction
end Positive.Active
end
