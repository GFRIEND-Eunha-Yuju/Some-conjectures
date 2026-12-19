import GenusRealFree40
import GenusActiveModels40
/-! # No occupied degree defect, including arbitrary real boundary spectra -/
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

/-- Neither a finite meridian condition nor a bound on the rank of the
analytic bundle is required for local freeness. -/
theorem degreeReadings_vb_real : (ℛ).toMod.VB := fun y ↦
  r.degreeReadings_vbAt_real h B y Set.univ n k isOpen_univ (Set.mem_univ _)

theorem degreeReadings_realize_iff_real (x : 𝓟) :
    Nonempty (Realization (ℛ).toMod) ↔
      (1 < finrank ℂ ((ℛ).valueSpace x) → ∀ y, lineSpan (ℛ).toMod y = ⊤) := by
  rw [r.degreeReadings_model_iff h W B n k x,
    and_iff_right (fun y _ ↦ r.degreeReadings_vb_real h W B n k y)]

theorem degreeReadings_realize_small_real
    (x : 𝓟) (hs : finrank ℂ ((ℛ).valueSpace x) ≤ 1) : Nonempty (Realization (ℛ).toMod) :=
  (r.degreeReadings_realize_iff_real h W B n k x).mpr (fun h' ↦ False.elim (not_lt.mpr hs h'))
end AtDegree

section Orders
variable {r h W} {n l : ℕ} {D : W.T.X.Line} {T : r.Twisted W D l}
local notation "Δ" => T.B.boundary.divisor
local notation "𝓟" => OffOn Δ Set.univ
local notation "ℛ" i => r.degreeReadings h T.B n ((i : ℕ) : ℤ) Set.univ

theorem no_occupied_defect : ¬ OccupiedDefect (h := h) (T := T) (n := n) := by
  rintro ⟨d,_,_,y,_,hfail,_⟩
  exact hfail (r.degreeReadings_vb_real h W T.B n (d : ℤ) y)

theorem rounded_order_iff_intervals (hn : 0 < n) (he : Even n) (hl : r.graphP₀ h n ≤ l)
    (ha : UpperPower h W n D) :
    RoundedOrder (h := h) (T := T) (n := n) ↔
      ¬ IntervalDefect (h := h) (T := T) (n := n) := by
  rw [rounded_order_iff_models hn he hl ha, and_iff_right no_occupied_defect]

theorem rounded_order_of_small_real (hn : 0 < n) (he : Even n) (hl : r.graphP₀ h n ≤ l)
    (ha : UpperPower h W n D)
    (hs : ∀ i ≤ r.graphP₀ h n, ∃ x : 𝓟, finrank ℂ ((ℛ i).valueSpace x) ≤ 1) :
    RoundedOrder (h := h) (T := T) (n := n) := by
  apply (rounded_order_iff_intervals hn he hl ha).mpr
  rintro ⟨a,c,hac,hc,hbad,_⟩
  obtain ⟨x,hx⟩ := hs c hc
  exact not_lt.mpr hx ((hbad c hac le_rfl).1 x)
end Orders
end SelectedFrame.Restriction
end Positive.Active
end
