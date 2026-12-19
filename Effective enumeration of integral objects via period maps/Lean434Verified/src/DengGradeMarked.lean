import DengGradeLog
import DengMatrixChange

/-! # Identifying the logarithmic matrix in the marking at a point

Use the actual map to the original open sheet, and not the maps to the
individual period domains as the two base maps. -/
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
set_option maxHeartbeats 4500000
set_option maxRecDepth 4096
open Deng.BlockRead
namespace ChartLift.Logged
variable {r h D} {x y : D.Z.ratPt} {p : ℤ} {b₁ l b₂ l₂ : ℕ}
    {C : r.ChartLift h D x p b₁ l} {C' : r.ChartLift h D x (p-1) b₂ l₂}
    (N : C.Logged C')

def marked (hy : y.val.support ∉ Δ) (hi : y ∈ N.chart.U) :
    BoxMarking.MatrixAt r h ((finBasis ℂ E₀).equivFun.symm : Cn k₀ ≃ₗ[ℂ] E₀) p N.chart hy hi where
  active := normalAxes (I₀ x).n (I₀ x).C.dim
  radius := (I₀ x).C.radius
  strip := (I₀ x).s
  δ := N.T.rad
  pos := N.T.pos
  le := N.T.le
  map := (I₀ x).plot
  mark := (I₀ x).m
  X := N.X
  Y := N.Y'
  offset := N.data.offset
  van := N.data.van
  mem := by
    change logFrameCoords N.data.w y - N.data.offset ∈ _
    rw [N.coord y hi]
    exact (I₀ x).zone_off N.T.sub ⟨⟨y,hy⟩,hi⟩
  coeff := by
    intro i
    exact congrArg (fun t => N.X.matrix N.Y' N.T.pos N.T.le N.data.offset i t)
      (N.coord y hi).symm

theorem marked_coord (hy : y.val.support ∉ Δ) (hi : y ∈ N.chart.U)
    {z : D.Z.ratPt} (hz : z ∈ N.chart.U) : (N.marked hy hi).coord z = (I₀ x).t z :=
  N.coord z hz

theorem marked_base (hy : y.val.support ∉ Δ) (hi : y ∈ N.chart.U)
    {z : D.Z.ratPt} (hz : z ∈ N.chart.U) : (N.marked hy hi).base z = (I₀ x).plot ((I₀ x).t z) :=
  congrArg (I₀ x).plot (N.coord z hz)

end ChartLift.Logged
#print axioms ChartLift.Logged.marked
#print axioms ChartLift.Logged.marked_coord
#print axioms ChartLift.Logged.marked_base
end SelectedFrame.Restriction
end Positive.Active
end
