import DengGraphActionNorm
import DengGraphDegreeTransport
import DengGraphLogBound

/-! # Logarithmic Higgs action on the actual graded readings -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 6500
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 850000

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
namespace SelectedFrame.Restriction
open scoped TensorProduct
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate Metric LocalFrames Deng Deng.BlockRead Deng.FilteredReadings.Coframe
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top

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

/-- On the whole sheet the actual Higgs operator acts from degree `k` to
`k - 1` in a logarithmic coframe at every centre, including crossings. -/
theorem readingHiggs_locallyActs (n : ℕ) (k : ℤ) :
    FilteredReadings.Coframe.LocallyActs (r.degreeReadings h D n k Set.univ)
      (r.degreeReadings h D n (k - 1) Set.univ) (r.readingHiggs h D n (U := Set.univ)) := by
  apply LocallyActs.of_axes
  intro y
  obtain ⟨z, hz⟩ := D.active_snc.exists_logChart y.val.support rfl
  choose w hw he using fun i ↦ D.Z.X.exists_regAt (z i)
  have hf : y ∈ logFrameLocus D.boundary.divisor w := ⟨hw, by simp_rw [he]; exact hz⟩
  obtain ⟨K, _, hb⟩ := ResolvedPluckerChart.graphDifferential_logAxis_punct
    (r := r) (h := h) (D := D) Set.univ hf
  refine ⟨_, w, hf, fun i ↦ ?_⟩
  refine r.readingHiggs_actionNear h D n k (fun p ↦ logAxis w p.val.val i) (K := K) ?_
    (r.readingHiggs_liftAt_logAxis_near h D n k Filter.univ_mem hf i)
  filter_upwards [hb] with p hp
  obtain ⟨I, hi, hI⟩ := hp
  exact ⟨I, hi, hI i⟩

end SelectedFrame.Restriction
end Positive.Active
end
