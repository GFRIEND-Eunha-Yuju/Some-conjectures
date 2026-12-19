import DengGradeMarked
import DengGradeOverlap

/-! # Compatibility on overlaps for the two actual adjacent grades

The base maps agree as germs on the interior. The change of lifted columns
is taken modulo the next filtration step, separately on both sides of the
arrow. This is enough to compare the matrix in every cotangent direction. -/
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
open LocalFrames Deng.GradedFrame
variable {Y U : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : U ⟶ P.O} {d₀ : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) d₀)

local notation "k₀" => finrank ℂ E₀
local notation "Δ" => (Set.range D.w.hom)ᶜ
local notation "𝒜" => r.generalSystem h D
local notation "I₀" => r.generalChart h D
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
open Deng.BlockRead
open Deng.AlgebraicBlocks
namespace ChartLift.Logged
variable {r h D} {x x' y : D.Z.ratPt} {p : ℤ} {b₁ l b₂ l₂ b₃ d b₄ d₂ : ℕ}
    {C : r.ChartLift h D x p b₁ l} {C' : r.ChartLift h D x (p-1) b₂ l₂}
    {K : r.ChartLift h D x' p b₃ d} {K' : r.ChartLift h D x' (p-1) b₄ d₂}
    (N : C.Logged C') (N' : K.Logged K')

theorem base_change (hy : y.val.support ∉ Δ) (hi : y ∈ N.chart.U) (hj : y ∈ N'.chart.U) :
    (N.marked hy hi).base =ᶠ[𝓝 y] (N'.marked hy hj).base := by
  have ho : IsOpen {z : D.Z.ratPt | z.val.support ∉ Δ} :=
    (𝒜).snc.isClosed.isOpen_compl.preimage (Scheme.pt.continuous_support.comp continuous_subtype_val)
  filter_upwards [N.T.op.mem_nhds hi,N'.T.op.mem_nhds hj,ho.mem_nhds hy] with z hz hz' hd
  rw [N.marked_base hy hi hz,N'.marked_base hy hj hz']
  exact (I₀ x).plot_agrees (I₀ x') (N.T.sub hz).1 (N'.T.sub hz').1 hd

set_option maxHeartbeats 520000
theorem marked_left (hy : y.val.support ∉ Δ) (hi : y ∈ N.chart.U) (v : Fin l) :
    (N.marked hy hi).X.v v ((N.marked hy hi).coord y) = N.X.v v ((I₀ x).t y) :=
  congrArg (N.X.v v) (N.coord y hi)

theorem marked_right (hy : y.val.support ∉ Δ) (hi : y ∈ N.chart.U) (v : Fin l₂) :
    (N.marked hy hi).Y.v v ((N.marked hy hi).coord y) = N.Y'.v v ((I₀ x).t y) :=
  congrArg (N.Y'.v v) (N.coord y hi)

theorem marked_frame (hy : y.val.support ∉ Δ) (hi : y ∈ N.chart.U) :
    (N.marked hy hi).mark.generalFrame ((N.marked hy hi).coord y) =
      (I₀ x).m.generalFrame ((I₀ x).t y) :=
  congrArg (I₀ x).m.generalFrame (N.coord y hi)

theorem marked_gauge (hy : y.val.support ∉ Δ) (hi : y ∈ N.chart.U) (q : ℤ) :
    (N.marked hy hi).mark.gauged q ((N.marked hy hi).coord y) = (I₀ x).m.gauged q ((I₀ x).t y) :=
  congrArg ((I₀ x).m.gauged q) (N.coord y hi)

theorem marked_source_coeff (hi : y ∈ N.chart.U) (u : Fin d) (v : Fin l) :
    fibreEval y ((N.chart.bu y hi).choose.repr (N'.chart.u u y) v) =
      fibreEval y ((C.A.basis y (N.left hi)).choose.repr (K.A.column u y) v) := by rfl

theorem marked_target_coeff (hi : y ∈ N.chart.U) (u : Fin d₂) (v : Fin l₂) :
    fibreEval y ((N.chart.bv y hi).choose.repr (N'.chart.v u y) v) =
      fibreEval y ((C'.A.basis y (N.right hi)).choose.repr (K'.A.column u y) v) := by rfl


/-- Replace the four pieces of a change of basis independently. In particular,
there is no change of the coefficient ring along the change of marking. -/
private theorem move_column {n m : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
    {c c' : Fin n → ℂ} {v v' : Fin n → Cn m} {u u' : Cn m}
    {f f' g g' : Cn m ≃ₗ[ℂ] W} {S S' : Submodule ℂ (Cn m)}
    (hc : ∀ i, c i = c' i) (hv : ∀ i, v i = v' i) (hu : u = u')
    (hf : f = f') (hg : g = g') (hs : S = S')
    (he : (∑ i, c' i • v' i) - f'.symm (g' u') ∈ S') :
    (∑ i, c i • v i) - (g.trans f.symm) u ∈ S := by
  rw [funext hc, funext hv, hu, hf, hg, hs]
  exact he

set_option maxHeartbeats 1100000 in
theorem marked_overlap (hy : y.val.support ∉ Δ) (hi : y ∈ N.chart.U) (hj : y ∈ N'.chart.U) :
    let A := N.marked hy hi
    let B := N'.marked hy hj
    let τ := (B.mark.generalFrame (B.coord y)).trans (A.mark.generalFrame (A.coord y)).symm
    A.base =ᶠ[𝓝 y] B.base ∧
    (∀ u, (∑ v, fibreEval y ((N.chart.bu y hi).choose.repr (N'.chart.u u y) v) • A.X.v v (A.coord y)) -
      τ (B.X.v u (B.coord y)) ∈ A.mark.gauged (p+1) (A.coord y)) ∧
    (∀ u, (∑ v, fibreEval y ((N.chart.bv y hi).choose.repr (N'.chart.v u y) v) • A.Y.v v (A.coord y)) -
      τ (B.Y.v u (B.coord y)) ∈ A.mark.gauged p (A.coord y)) := by
  intro A B τ
  refine ⟨N.base_change N' hy hi hj,fun u => ?_,fun u => ?_⟩
  · have e := C.quotient_change K (y := y) N.T.le N.T.fits N'.T.le N'.T.fits
      (N.T.sub hi) (N'.T.sub hj) hy (C.A.basis y (N.left hi)).choose
      (C.A.basis y (N.left hi)).choose_spec u
    exact move_column (N.marked_source_coeff N' hi u) (N.marked_left hy hi)
      (N'.marked_left hy hj u) (N.marked_frame hy hi) (N'.marked_frame hy hj)
      (N.marked_gauge hy hi (p+1)) e
  · have e := C'.quotient_change K' (y := y) N.T.le N.T.fits' N'.T.le N'.T.fits'
      (N.T.sub hi) (N'.T.sub hj) hy (C'.A.basis y (N.right hi)).choose
      (C'.A.basis y (N.right hi)).choose_spec u
    have hg := congrArg (fun q => (I₀ x).m.gauged q ((I₀ x).t y)) (sub_add_cancel p 1).symm
    exact move_column (N.marked_target_coeff N' hi u) (N.marked_right hy hi)
      (N'.marked_right hy hj u) (N.marked_frame hy hi) (N'.marked_frame hy hj)
      ((N.marked_gauge hy hi p).trans hg) e
end ChartLift.Logged

#print axioms ChartLift.Logged.base_change
#print axioms ChartLift.Logged.marked_overlap
end SelectedFrame.Restriction
end Positive.Active
end
