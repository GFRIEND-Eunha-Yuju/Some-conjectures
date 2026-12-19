import DengGraphWeightApplications
import DengOneDegree
import DengSheetBig

/-! # One-sided comparison for an even real-weight Griffiths power on a deep sheet -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open Scheme.IdealSheafData
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization PureFrameTate
open Deng Deng.MetricCocycle
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc FinitePatch.sm
  SelectedFrame.Restriction.top WindowCompletion.inc SheetModel.integral SheetModel.smooth
  SheetModel.proj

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
    (W : WindowCompletion P.O)

/-- The gauge chooses the graded line. The upper estimate on the base gives an
    effective comparison into that same line, not an equality of markings. -/
theorem gradeFrames_big_of_power {n l : ℕ} {D : W.T.X.Line}
    (ha : BasePower h W n D) (he : Even n) (T : r.Twisted W D l)
    (hg : r.griffithsLogGauge h T.B) :
    ∃ N : T.B.Z.X.Line, r.GradeWeightFrames h W T.B n N ∧
      Eff (N / T.B.μ.hom.lineMap D) ∧ Big N ∧
      Big (N / boundaryLine T.B.boundary.divisor ^ l) ∧
      Big (N / boundaryLine T.B.boundary.divisor ^ (l + 1)) := by
  obtain ⟨k,rfl⟩ := even_iff_exists_two_mul.mp he
  obtain ⟨N,hN⟩ := r.gradeReading_of_gauge h W T.B hg k
  have hu := upper_of_power h W ha
  have heff : Eff (N / T.B.μ.hom.lineMap D) :=
    TorsionDet.eff_iff_hom.mpr (r.initial_of_upper h W T.B hu hN.marked)
  exact ⟨N,hN,heff,T.big_of_eff heff,
    T.big_div_boundary_of_eff heff (Nat.le_succ l),
    T.big_div_boundary_of_eff heff le_rfl⟩

#print axioms gradeFrames_big_of_power
end SelectedFrame.Restriction
end Positive.Active
