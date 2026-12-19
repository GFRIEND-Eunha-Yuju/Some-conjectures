import DengMatrixDescent
import HiggsGeneralGlue

/-! # Transport of graded frames attached to actual period markings

The filtration and the polarizing form are transported by the same linear
map on any two points above the same base point.  On a deck generator this
map is constant, so analytic columns in the joint-character gauge have
single-valued differential matrices, with no arithmetic restriction on the
monodromy eigenvalues.
-/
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
local notation "N₀" => Commutant (J := J) G H F.A F.q F.i₀
local notation "E₀" => (ℂ ⊗[ℝ] N₀)
open Higgs.Plucker.Transverse Descent

namespace BoxMarking
variable {r h a} {n d : ℕ} {A : Finset (Fin n)} {A' : Finset (Fin d)}
    {ρ s ρ' s' : ℝ} {φ : Cn n → P.O.ratPt} {ψ : Cn d → P.O.ratPt}
    (m : r.BoxMarking h a φ A ρ s) (m' : r.BoxMarking h a ψ A' ρ' s')

theorem pairing_at {z : Cn n} (hz : z ∈ logBox A ρ) :
    r.markedPairing b m.u = r.markedPairing b (m.σ z) := by
  let U := logBox A ρ
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp (logBox_convex A).isPreconnected
  rw [← m.base]
  exact ((r.markedPairing_flat h).comp_continuous
    (continuousOn_iff_continuous_domRestrict.mp m.cont)).apply_eq_of_preconnectedSpace
      ⟨_,logCenter_mem A m.hs m.hsρ⟩ ⟨z,hz⟩

/-- Both assertions use the *actual* two markings, with different centres allowed. -/
theorem marking_transport {z : Cn n} {w : Cn d} (hz : z ∈ logBox A ρ) (hw : w ∈ logBox A' ρ')
    (he : φ (logProjection A z) = ψ (logProjection A' w)) :
    let e := r.recoordinate a (m.σ z) (m'.σ w)
    Carries e (m.q z) (m'.q w) ∧
      ∀ u v, (r.markedModel h a m'.u).h (e u) (e v) = (r.markedModel h a m.u).h u v := by
  have hy := m.proj z hz
  have hy' := (m'.proj w hw).trans he.symm
  have hd : r.recoordinate a (m.σ z) (m'.σ w) = (a.trans (LinearEquiv.baseChange ℝ ℂ N₀ N₀
      (r.frameChange ⟨_,hy⟩ ⟨_,hy'⟩))).trans a.symm := by
    rw [r.frameChange_complex, recoordinate, markingToFibre, markingToFibre,
      r.coord_eq rfl hy, r.coord_eq rfl hy']
    rfl
  have hm := r.frameChange_matches h ⟨_,hy⟩ ⟨_,hy'⟩
  dsimp only
  constructor
  · intro j v
    rw [m'.fil w hw,m.fil z hz,hd]
    simp only [markedFil,Submodule.mem_comap,LinearEquiv.coe_coe,LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply]
    exact hm.step j (a v)
  · intro u v
    rw [r.markedModel_form,r.markedModel_form,m.pairing_at hz,m'.pairing_at hw,hd]
    simp only [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
    exact hm.pair (a u) (a v)

theorem step_transport {i : Fin n} (hi : i ∈ A) :
    ∃ e : Cn k ≃ₗ[ℂ] Cn k, e.toLinearMap = m.transition i ∧
      (∀ u v, (r.markedModel h a m.u).h (e u) (e v) = (r.markedModel h a m.u).h u v) ∧
      ∀ z ∈ logBox A ρ, Carries e (m.q z) (m.q (step i z)) := by
  let x := logCenter A s
  have hx : x ∈ logBox A ρ := logCenter_mem A m.hs m.hsρ
  let e := r.recoordinate a (m.σ x) (m.σ (step i x))
  have he : e.toLinearMap = m.transition i := m.transition_eq hi hx
  have hc (z : Cn n) (hz : z ∈ logBox A ρ) :=
    m.marking_transport m hz (step_mem hi hz) (congrArg φ (step_proj hi z).symm)
  refine ⟨e,he,(hc x hx).2,fun z hz => ?_⟩
  have he' : e = r.recoordinate a (m.σ z) (m.σ (step i z)) :=
    LinearEquiv.ext fun v => DFunLike.congr_fun (he.trans (m.transition_eq hi hz).symm) v
  rw [he']; exact (hc z hz).1

abbrev gaugeAt (z : Cn n) := fullGauge m.commute m.character_unit A z

theorem gaugeAt_step {i : Fin n} (hi : i ∈ A) (z : Cn n) (v : Cn k) :
    m.gaugeAt (step i z) v = m.transition i (m.gaugeAt z v) :=
  fullGauge_step m.commute m.character_unit hi z v

/-- No choice of a branch enters the statement. -/
theorem gaugeAt_mem_iff {z : Cn n} (hz : z ∈ logBox A ρ) (p : ℤ) (v : Cn k) :
    m.gaugeAt z v ∈ (m.q z).fil p ↔
    m.gaugeAt (logBranch A (logProjection A z)) v ∈ (m.q (logBranch A (logProjection A z))).fil p := by
  have ht := logProjection_mem (m.hs.trans m.hsρ) hz
  have hb := logBranch_mem ht
  have hc := m.marking_transport m hz hb (congrArg φ (logProjection_branch ht).symm)
  have he : r.recoordinate a (m.σ z) (m.σ (logBranch A (logProjection A z))) (m.gaugeAt z v) =
      m.gaugeAt (logBranch A (logProjection A z)) v := by
    change (r.markingToFibre a _).symm ((r.markingToFibre a (m.σ z)) (m.gaugeAt z v)) = _
    rw [LinearEquiv.symm_apply_eq]
    exact DFunLike.congr_fun (m.generalFrame_down hz).symm v
  exact ((hc.1 p (m.gaugeAt z v)).symm.trans (by rw [he]))

variable {l l' : ℕ} {p : ℤ} {δ : ℝ}

theorem read_step (X : ProjectedFrame m.q A δ p l)
    (v : Fin l → Cn n → Cn k) (hv : ∀ i z, X.lift i z = m.gaugeAt z (v i (logProjection A z)))
    {i : Fin n} (hi : i ∈ A) {e : Cn k ≃ₗ[ℂ] Cn k} (he : e.toLinearMap = m.transition i)
    (hiso : ∀ u v, (r.markedModel h a m.u).h (e u) (e v) = (r.markedModel h a m.u).h u v)
    {z : Cn n} (hc : Carries e (m.q z) (m.q (step i z))) (w : Cn l) :
    X.read (step i z) w = e (X.read z w) := by
  simp only [ProjectedFrame.read,Fintype.linearCombination_apply,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [hv,hv,m.gaugeAt_step hi,step_proj hi,← he,LinearEquiv.coe_coe,hc.graded_projection hiso]

theorem deck_of_gauge (hsub : logBox A δ ⊆ logBox A ρ) (X : ProjectedFrame m.q A δ p l) (Y : ProjectedFrame m.q A δ (p-1) l')
    (v : Fin l → Cn n → Cn k) (w : Fin l' → Cn n → Cn k)
    (hv : ∀ i z, X.lift i z = m.gaugeAt z (v i (logProjection A z)))
    (hw : ∀ i z, Y.lift i z = m.gaugeAt z (w i (logProjection A z))) : X.Deck Y := by
  intro i hi
  obtain ⟨e,he,hiso,hc⟩ := m.step_transport hi
  exact ⟨e,hiso,fun z hz => ⟨hc z (hsub hz),m.read_step X v hv hi he hiso (hc z (hsub hz)),
    m.read_step Y w hw hi he hiso (hc z (hsub hz))⟩⟩

#print axioms marking_transport
#print axioms step_transport
#print axioms gaugeAt_mem_iff
#print axioms deck_of_gauge
end BoxMarking
end SelectedFrame.Restriction
end Positive.Active
end
