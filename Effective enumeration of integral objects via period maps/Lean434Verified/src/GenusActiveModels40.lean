import GenusActiveFree40
import GenusMarkComplete40
import GenusBoundaryModels40
/-! # Models and the marked order at arbitrary intersections of the boundary components -/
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

/-- All degrees and all boundary intersections. No separation of inactive axes. -/
theorem degreeReadings_vb_meridians
    (hm : ∀ y : B.Z.ratPt, y.val.support ∈ Δ → r.BoundaryMeridians h B y) :
    (ℛ).toMod.VB := by
  apply (r.degreeReadings_vb_iff h W B n k).mpr
  intro y hy
  exact r.degreeReadings_vbAt_meridians h B y Set.univ n k isOpen_univ (Set.mem_univ _) (hm y hy)

theorem degreeReadings_realize_iff_meridians
    (hm : ∀ y : B.Z.ratPt, y.val.support ∈ Δ → r.BoundaryMeridians h B y) (x : 𝓟) :
    Nonempty (Realization (ℛ).toMod) ↔
      (1 < finrank ℂ ((ℛ).valueSpace x) → ∀ y, lineSpan (ℛ).toMod y = ⊤) := by
  rw [r.degreeReadings_model_iff h W B n k x,
    and_iff_right (fun y _ ↦ r.degreeReadings_vb_meridians h W B n k hm y)]

theorem degreeReadings_realize_small_meridians
    (hm : ∀ y : B.Z.ratPt, y.val.support ∈ Δ → r.BoundaryMeridians h B y)
    (x : 𝓟) (hs : finrank ℂ ((ℛ).valueSpace x) ≤ 1) : Nonempty (Realization (ℛ).toMod) :=
  (r.degreeReadings_realize_iff_meridians h W B n k hm x).mpr (fun h' ↦ False.elim (not_lt.mpr hs h'))
end AtDegree

section Orders
variable {r h W} {n l : ℕ} {D : W.T.X.Line} {T : r.Twisted W D l}
local notation "Δ" => T.B.boundary.divisor
local notation "𝓟" => OffOn Δ Set.univ
local notation "ℛ" i => r.degreeReadings h T.B n ((i : ℕ) : ℤ) Set.univ

theorem no_occupied_defect_of_meridians
    (hm : ∀ y : T.B.Z.ratPt, y.val.support ∈ Δ → r.BoundaryMeridians h T.B y) :
    ¬ OccupiedDefect (h := h) (T := T) (n := n) := by
  rintro ⟨d,_,_,y,hy,hfail,_⟩
  exact hfail (r.degreeReadings_vbAt_meridians h T.B y Set.univ n (d : ℤ) isOpen_univ
    (Set.mem_univ _) (hm y hy))

theorem rounded_order_iff_meridians (hn : 0 < n) (he : Even n) (hl : r.graphP₀ h n ≤ l)
    (ha : UpperPower h W n D)
    (hm : ∀ y : T.B.Z.ratPt, y.val.support ∈ Δ → r.BoundaryMeridians h T.B y) :
    RoundedOrder (h := h) (T := T) (n := n) ↔
      ¬ IntervalDefect (h := h) (T := T) (n := n) := by
  rw [rounded_order_iff_models hn he hl ha, and_iff_right (no_occupied_defect_of_meridians hm)]

/-- The point testing rank may vary with the degree. -/
theorem rounded_order_of_small_meridians (hn : 0 < n) (he : Even n) (hl : r.graphP₀ h n ≤ l)
    (ha : UpperPower h W n D)
    (hm : ∀ y : T.B.Z.ratPt, y.val.support ∈ Δ → r.BoundaryMeridians h T.B y)
    (hs : ∀ i ≤ r.graphP₀ h n, ∃ x : 𝓟, finrank ℂ ((ℛ i).valueSpace x) ≤ 1) :
    RoundedOrder (h := h) (T := T) (n := n) := by
  apply (rounded_order_iff_meridians hn he hl ha hm).mpr
  rintro ⟨a,c,hac,hc,hbad,_⟩
  obtain ⟨x,hx⟩ := hs c hc
  exact not_lt.mpr hx ((hbad c hac le_rfl).1 x)
end Orders
#print axioms degreeReadings_vb_meridians
#print axioms degreeReadings_realize_iff_meridians
#print axioms degreeReadings_realize_small_meridians
#print axioms no_occupied_defect_of_meridians
#print axioms rounded_order_iff_meridians
#print axioms rounded_order_of_small_meridians
end SelectedFrame.Restriction
end Positive.Active
end
