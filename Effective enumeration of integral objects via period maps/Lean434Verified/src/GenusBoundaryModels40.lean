import GenusBoundaryFree40
import DengGraphDegreeModels

/-! # Global models for separated active components

A joint unipotent bound on the selected meridians proves local freeness for
all degrees. Only the higher-rank generation test survives in algebraization.
-/
open Filter Topology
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
    (W : WindowCompletion P.O)
open Deng.AlgebraicBlocks Deng.AlgebraicBlocks.FinitePresent Deng.TorsionDet Deng.BlockRead Higgs
open scoped Deng.FilteredReadings
open Deng.AlgebraicBlocks.VBAlgebraize
section AtDegree
variable {Y : SchFT ℂ} {π : Y ⟶ P.O} {m : ℕ}
    (B : SheetModel π W.j (AtlasArc F.B F.C.covering F.C.laws W.j) m) (n : ℕ) (k : ℤ)
local notation "Δ" => B.boundary.divisor
local notation "𝓟" => OffOn Δ Set.univ
local notation "ℛ" => r.degreeReadings h B n k Set.univ
local notation "Ξ" => (Set.range B.w.hom)ᶜ

theorem degreeReadings_vb_separated (hc : IsClosed (Ξ \ Δ))
    (hm : ∀ y : B.Z.ratPt, y.val.support ∈ Δ → r.BoundaryMeridians h B y) :
    (ℛ).toMod.VB := by
  apply (r.degreeReadings_vb_iff h W B n k).mpr
  intro y hy
  have he : Δ =ᶠ[𝓝 y.val.support] Ξ := by
    apply eventuallyEqSet_iff.mpr
    filter_upwards [hc.isOpen_compl.eventually_mem (show y.val.support ∈ (Ξ \ Δ)ᶜ from
      fun h ↦ h.2 hy)] with z hz
    exact ⟨fun hh ↦ B.active_subset_w hh,fun hh ↦ Classical.byContradiction fun ha ↦ hz ⟨hh,ha⟩⟩
  exact (r.degreeReadings_freeAt_boundary h B y Set.univ n k isOpen_univ
    (Set.mem_univ _) (hm y hy) he).vbAt

theorem degreeReadings_realize_separated (hc : IsClosed (Ξ \ Δ))
    (hm : ∀ y : B.Z.ratPt, y.val.support ∈ Δ → r.BoundaryMeridians h B y)
    (x : 𝓟) (hs : 1 < finrank ℂ ((ℛ).valueSpace x) → ∀ y, lineSpan (ℛ).toMod y = ⊤) :
    Nonempty (Realization (ℛ).toMod) := by
  exact (r.degreeReadings_model_iff h W B n k x).mpr
    ⟨fun y _ ↦ r.degreeReadings_vb_separated h W B n k hc hm y,hs⟩

theorem degreeReadings_realize_small (hc : IsClosed (Ξ \ Δ))
    (hm : ∀ y : B.Z.ratPt, y.val.support ∈ Δ → r.BoundaryMeridians h B y)
    (x : 𝓟) (hs : finrank ℂ ((ℛ).valueSpace x) ≤ 1) : Nonempty (Realization (ℛ).toMod) :=
  r.degreeReadings_realize_separated h W B n k hc hm x (fun h' ↦ False.elim (not_lt.mpr hs h'))

#print axioms degreeReadings_vb_separated
#print axioms degreeReadings_realize_separated
#print axioms degreeReadings_realize_small
end AtDegree
end SelectedFrame.Restriction
end Positive.Active
end
