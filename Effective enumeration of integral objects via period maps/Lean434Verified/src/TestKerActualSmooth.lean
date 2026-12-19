import TestKerSmoothBase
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

/-- The smoothness conclusion of `KernelTest` for the actual degree readings,
for every ordinary point, even with vanishing only at the centre. -/
theorem degree_kernel_smooth (k : ℤ) {a : ℕ} (x : Off Δ₀)
    (s : Fin a → (r.degreeReadings h D n k Set.univ).toMod.Raw)
    (hs : ∀ j, (r.degreeReadings h D n k Set.univ).toMod.RegAt x.val (s j))
    (hk : ∀ j, ∀ u : Tg x.val, r.readingHiggs h D n (⟨x,trivial⟩ : Ω₀) u
      ((r.degreeReadings h D n k Set.univ).offValue ⟨x,trivial⟩ (s j x.val)) = 0)
    (hl : LinearIndependent ℂ (fun j ↦ (r.degreeReadings h D n k Set.univ).hodgeRead x (s j x.val))) :
    SmoothAt (fun z ↦ Real.log ‖(gram (r.degreeReadings h D n k Set.univ).hodgeRead s z).det‖) x.val := by
  let p : Ω₀ := ⟨x,trivial⟩
  let I : r.ResolvedPluckerChart h D := (r.positiveCocycle h D).anchor x
  have hi : p.val.val ∈ I.domain := (r.positiveCocycle h D).mem_anchor x
  let a₀ := fun q : Ω₀ ↦ q.val.val
  have ha : HolAt a₀ p := hol_val_val p
  have hi₀ : HolIsoAt a₀ p := OffOn.holIsoAt_val_val D.active_snc.isClosed univ_mem
  have hy := hi₀.hasDim_iff.mpr (D.Z.π.hasDim_an p.val.val)
  have hh : ChartHorizontal {p} (I.patch.flag ∘ a₀) :=
    ChartHorizontal.comp I.patch.horizontal I.opened I.patch.hol (p := a₀) (D := {p})
      (by rintro _ rfl; exact ha) (by rintro _ rfl; exact hi.1)
  let C := r.degreeReadings h D n k Set.univ
  have hne : (gram C.hodgeRead s x.val).det ≠ 0 := by
    rw [gram,dite_eq_left x.property]
    exact Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hl
  refine (I.degree_kernel_gram n k p hi s hs hk).elim (fun v e ↦ ?_)
  exact projected_logdet_smooth (V := E₀) (ι := T₊) hi₀ hy hh (Set.mem_singleton p) k v e.1
    (gram C.hodgeRead s) hne (e.2.2.mono fun _ hz ↦ hz.2)
end SelectedFrame.Restriction
end Positive.Active
end
