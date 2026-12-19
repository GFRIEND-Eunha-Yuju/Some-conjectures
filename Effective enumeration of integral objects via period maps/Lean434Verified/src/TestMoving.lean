import PMKernel42
import DengRankCurveTest
import PMMargin42

/-! Generic nonpositivity of the saturated determinant on *all* the integral
closed curves used to define `NOne`, including singular curves. No metric on
a closed stratum is needed. A single exceptional locus works simultaneously. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.Analytic.Kahler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 650000
namespace Positive.Active.Deng.SatSingular
open Higgs.Plucker SatPositive GramTransition GraphKernel
open Analytic.Form SmoothMetric Scheme.IdealSheafData SelectedFrame.GriffithsPatch
attribute [local instance] IsProjective.isProper
variable {Z : SchFT ℂ} [Smooth Z.π] [IsProjective Z.π] [IsIntegral Z.X]
   {D : Set Z.X} {S : Z.X.Line} {ψ : Z.ratPt → ℝ}

omit [Smooth Z.π] [IsIntegral Z.X] in
/-- The projective variety has a fixed exceptional divisor; the test is
literally the evaluation of the numerical class on a closed integral curve. -/
theorem curve_nonpos_of_weight (hd : IsClosed D)
    (hg : ∀ y : Z.ratPt, y.val.support ∉ D → Good (frames (Z.holLine cxPt S⁻¹)) ψ y)
    (hs : SlowAtEdge D S⁻¹ ψ) (t : Numerical.Test Z.X) (ho : ¬ Set.range t.i ⊆ D) :
    (numClass S).val t ≤ 0 := by
  have := t.integral
  have := t.closed
  have := IsProjective.of_isClosedImmersion t.i
  have hp : IsProjective (t.i ≫ Z.π) := IsProjective.comp ..
  have := IsProjective.isProper (t.i ≫ Z.π)
  have : IsSFT (t.i ≫ Z.π) := by constructor
  let C : SchFT ℂ := ⟨t.C,t.i ≫ Z.π⟩
  let f : C ⟶ Z := ⟨t.i,rfl⟩
  have ha := approximable_pullback_integral_curve f t.dim.le hd ho hg hs
  change Approximable (t.i.lineMap S⁻¹) at ha
  rw [map_inv] at ha
  have h := (approximable_dual_iff_degree_nonpos (t.i ≫ Z.π) t.dim).mp ha
  change (degree (t.i.lineMap S) : ℝ) ≤ 0
  exact_mod_cast h

/-- This predicate only mentions the ordinary cone of numerical classes;
it does not refer to a particular period map, grading, metric or dimension. -/
def NonpositiveOnMoving (X : Scheme.{0}) (M : X.Line) : Prop :=
  ∃ E : Set X, IsClosed E ∧ Eᶜ.Nonempty ∧
    ∀ t : Numerical.Test X, ¬ Set.range t.i ⊆ E → (numClass M).val t ≤ 0

section
variable {r : ℕ} {bad : Set Z.X} {B : ModSh.{0,0,0} (HolSheaf Z.ratPt)} {H : Off D → Type}
  [∀ p, NormedAddCommGroup (H p)] [∀ p, InnerProductSpace ℂ (H p)]
  {J : Readout B H} {K : ∀ p : Off D, B p.val → Prop}

theorem GraphKernel.Data.moving_and_trace (h : Data J K r S⁻¹ bad ψ) (hd : IsClosed D)
    (hne : Dᶜ.Nonempty) (ht : ∀ p : Off D, p.val.val.support ∉ bad → KernelTest J K r p) :
    NonpositiveOnMoving Z.X S ∧
    ∀ (τ : KForm Z.ratPt) (x : Z.ratPt) (ξ : Form Z.ratPt),
      (frames (Z.holLine cxPt S⁻¹)).HasMetric ξ → 0 ≤ traceDegree τ x ξ := by
  obtain ⟨E,he,hc,_,ho,hg,hs⟩ := h.moving hd ht (h.generic hd hne)
  have hp : Eᶜ.Nonempty := ⟨_,ho⟩
  refine ⟨⟨E,he,hp,curve_nonpos_of_weight he hg hs⟩,?_⟩
  intro τ x ξ hm
  let : PreconnectedSpace Z.ratPt := (Z.preconnected_complex_pt_iff cxPt).mpr inferInstance
  have loc := (IsLocallyConstant.iff_eventually_eq (cdim (X := Z.ratPt))).mpr cdim_eventually
  have dim : PureDim Z.ratPt (cdim x) := fun y ↦ hasDim_iff.mpr (loc.apply_eq_of_preconnectedSpace y x)
  exact hs.trace_of_cartier he hc hp hg dim τ x hm
end
#print axioms curve_nonpos_of_weight
#print axioms GraphKernel.Data.moving_and_trace
end Positive.Active.Deng.SatSingular
end
