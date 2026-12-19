import TestTPJoin
import TestKerActualDisc
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Bridge434.Jac Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.Analytic.Kahler OAI.NumberTheory.EffectiveVojta
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open Scheme.IdealSheafData
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open Filter Topology Function
set_option maxRecDepth 1940
namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization PureFrameTate
open Deng Deng.MetricCocycle
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc FinitePatch.sm
  FinitePatch.irr FinitePatch.ne WindowCompletion.sm WindowCompletion.integral WindowCompletion.proj
  SelectedFrame.Restriction.top WindowCompletion.inc SheetModel.integral SheetModel.smooth
  SheetModel.proj IsProjective.isProper

namespace SelectedFrame.Restriction
open GriffithsPatch
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
open PolyDisc Metric LocalFrames
variable {Y A : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : A ⟶ P.O} {m : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) m)
open Deng.GradeDet Deng.TensorBlocks Deng.GriffithsPower Deng.MetricCocycle
open scoped Deng.FilteredReadings
open Deng.GraphReadChart Deng.TensorGrading ImmersedPolarized Q478.Twelve.PolarizedDifferential
open Deng.SatSingular.GraphKernel
local notation "S₊" => Finset.Ioc (0 : ℤ) (2 * width M)
local notation "E₀" => chartSpace G b F.A F.q F.i₀
variable (n : ℕ)
local notation "u₊" => r.graphGradeRanks h
local notation "w₊" => weight (S₊)
local notation "σ₊" => sizeAt n (w₊) (u₊)
local notation "T₊" => Factors n (w₊) (u₊)
local notation "E₊" => Flat (σ₊) E₀
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
local notation "Δ₀" => D.boundary.divisor
local notation "Ω₀" => OffOn Δ₀ Set.univ

/-- The ordinary analytic curvature test for the genuine tensor readings.
The Higgs vanishing used in the proof is solely that at `x`. -/
theorem degree_kernel_test (k : ℤ) (a : ℕ) (x : Off Δ₀) :
    KernelTest (r.degreeReadings h D n k Set.univ).hodgeRead
      (fun p v ↦ ∀ u : Tg p.val, r.readingHiggs h D n (⟨p,trivial⟩ : Ω₀) u
        ((r.degreeReadings h D n k Set.univ).offValue ⟨p,trivial⟩ v) = 0) a x := by
  intro s hs hk hl
  refine ⟨r.degree_kernel_smooth h D n k x s hs (hk x) hl, ?_⟩
  intro γ hγ he
  obtain ⟨hQ,hh,v,ha,_,hd,hg⟩ := r.degree_kernel_disc_jet h D n k x s hs (hk x) hγ he
  have hdet : (gram (r.degreeReadings h D n k Set.univ).hodgeRead s (γ 0)).det ≠ 0 := by
    rw [he,gram,dite_eq_left x.property]
    exact Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hl
  rw [hg.self_of_nhds.2] at hdet
  have hc := TensorFlag43.contact_tensor hQ hh v ha hd (hg.mono fun _ hz ↦ hz.1) hdet
  refine hc.congr ?_
  filter_upwards [hg] with t ht
  rw [ht.2]

#print axioms degree_kernel_test
end SelectedFrame.Restriction
end Positive.Active
end
