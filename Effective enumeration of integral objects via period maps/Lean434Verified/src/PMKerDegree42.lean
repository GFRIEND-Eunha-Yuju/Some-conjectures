import PMKernel42
import DengTensorStepDerivative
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
namespace Positive.Active.Deng.FilteredReadings
variable {Y : SchFT ℂ} {D : Set Y.X} {ι E W : Type} [AddCommGroup E] [Module ℂ E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (C : FilteredReadings D Set.univ ι E W)

/-- A regular raw section lifts in every marking, with its pointwise ordinary
values as the actual represented function. -/
theorem liftAt_offValue_of_regAt (p : OffOn D Set.univ) {s : C.toMod.Raw}
    (hs : C.toMod.RegAt p.val.val s) :
    C.LiftAt (fun q ↦ C.offValue q (s q.val.val)) p := by
  obtain ⟨v,hv⟩ := C.regAt_iff.mp hs
  obtain ⟨w,hw,he⟩ := (s p.val.val).property
  have hv' : C.Weight v p.val.val := hw.congr (Germ.coe_eq.mp (he.trans hv.self_of_nhds.symm))
  have hl := hv'.1
  rw [punctOn_eq_nhds_off] at hl
  apply hl.self_of_nhds.congr
  filter_upwards [(hol_val_val p).continuousAt.eventually hv] with q hq
  exact (C.offValue_rep q hq).symm
end Positive.Active.Deng.FilteredReadings

namespace Positive.Active.Deng.SatSingular.GraphKernel
/-- Polarization after a change of marking. The source is an algebraic
module and need not carry a norm. -/
theorem inner_of_lengths {E W W' : Type} [AddCommGroup E] [Module ℂ E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℂ W']
    (A : E →ₗ[ℂ] W) (B : E →ₗ[ℂ] W') (he : ∀ v, ‖A v‖ = ‖B v‖) (x y : E) :
    inner ℂ (A x) (A y) = inner ℂ (B x) (B y) := by
  rw [inner_eq_sum_norm_sq_div_four,inner_eq_sum_norm_sq_div_four]
  simp only [← map_smul, ← map_add, ← map_sub, he]
open Positive.Active.Deng.GradeDet
/-- Polarization with an algebraic tensor source. -/
theorem tensor_inner_of_lengths {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} (Q : Flag M) {ι : Type} [Fintype ι] [DecidableEq ι]
    {E W : Type} [AddCommGroup E] [Module ℂ E] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (A : E →ₗ[ℂ] W) (B : E →ₗ[ℂ] PiTensorProduct ℂ (fun _ : ι ↦ V))
    (he : ∀ v, tensorHodgeNorm Q (B v) = ‖A v‖) (x y : E) :
    inner ℂ (A x) (A y) = inner ℂ (tensorHodgeCoords Q ι (B x)) (tensorHodgeCoords Q ι (B y)) :=
  inner_of_lengths A ((tensorHodgeCoords Q ι).toLinearMap.comp B) (fun v ↦ (he v).symm) x y
end Positive.Active.Deng.SatSingular.GraphKernel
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
namespace ResolvedPluckerChart
variable {r h D} (I : r.ResolvedPluckerChart h D)

/-- Polarize the actual off-boundary transport, with no change of the scalar metric. -/
theorem degree_pairing (k : ℤ) {U : Set D.Z.ratPt} {p : OffOn D.boundary.divisor U} (hi : p.val.val ∈ I.domain) (x y : E₊) :
    inner ℂ ((r.degreeReadings h D n k U).metric p x) ((r.degreeReadings h D n k U).metric p y) =
      inner ℂ (tensorHodgeCoords (I.patch.flag p.val.val) (T₊) ((r.degreeReadings h D n k U).read I p hi x))
        (tensorHodgeCoords (I.patch.flag p.val.val) (T₊) ((r.degreeReadings h D n k U).read I p hi y)) := by
  have he := r.gradeReadings_metric_read h D n p I hi
  exact tensor_inner_of_lengths (ι := T₊) (I.patch.flag p.val.val)
    ((r.degreeReadings h D n k U).metric p) ((r.degreeReadings h D n k U).read I p hi) he x y
set_option maxHeartbeats 1600000
private theorem step_after_zero {E : Type} [AddCommGroup E] [Module ℂ E]
    (g : HodgeGrading ℂ E) (d : ℤ) {z : E} (hm : z ∈ g.step (d-1))
    (hz : g.proj (d-1) z = 0) : z ∈ g.step d := by
  have hs := (Deng.GraphReadScalar.proj_zero_iff g hm).mp hz
  rwa [sub_add_cancel] at hs

/-- In the actual graph tensor filtration the derivative of a killed section
lies in the original step, not only in the preceding one. -/
theorem degree_kernel_derivative (k : ℤ) {U : Set D.Z.ratPt} {p : OffOn D.boundary.divisor U}
    (hi : p.val.val ∈ I.domain) (hU : U ∈ 𝓝 p.val.val)
    {s : OffOn D.boundary.divisor U → E₊} (hs : (r.degreeReadings h D n k U).LiftAt s p)
    (hk : ∀ u : Tg p.val.val, r.readingHiggs h D n p u (s p) = 0) :
    ∃ v : OffOn D.boundary.divisor U → E₊, (∀ l : Dual ℂ (E₊), HolAt (fun q ↦ l (v q)) p) ∧
      (∀ᶠ q in 𝓝 p, ∀ hq : q.val.val ∈ I.domain,
        v q ∈ (r.degreeReadings h D n k U).step I q ∧
        (r.degreeReadings h D n k U).proj I q (v q) = (r.degreeReadings h D n k U).read I q hq (s q)) ∧
      ∀ w : Tg p, tensorDerHol (ι := T₊) (V := E₀) v p w ∈ (r.degreeReadings h D n k U).step I p := by
  refine (hs I hi).elim (fun v e ↦ ?_)
  have hv := e.1
  have ht := e.2
  refine ⟨v,hv,ht,fun w ↦ ?_⟩
  have hm : ∀ᶠ q in 𝓝 p, v q ∈ (r.degreeReadings h D n k U).step I q := by
    filter_upwards [ht,(hol_val_val p).continuousAt.eventually (I.open_domain.eventually_mem hi)]
      with q hq hqi using (hq hqi).1
  have de := I.degree_lift_derivative n (k := k) (U := U) (p := p) (v := v)
    (z := s p) hi hU hv hm (ht.self_of_nhds hi).2 w
  have hz := de.2.trans ((congrArg ((r.degreeReadings h D n (k-1) U).read I p hi) (hk _)).trans (map_zero _))
  exact step_after_zero (total (T₊) (I.patch.flag p.val.val)) k de.1 hz
end ResolvedPluckerChart
end SelectedFrame.Restriction
end Positive.Active
end
