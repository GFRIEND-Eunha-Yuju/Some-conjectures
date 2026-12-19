import DengGradePatch
import DengLogChange

/-! # Logarithmic matrices in the actual quotient sheaves

The two sheaf frames, their weights and the interior coefficients are
constructed together. The coordinate comparison refers to the actual
functions on a neighbourhood and not merely to the dimension of a chart. -/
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

namespace GeneralChart
variable {r h a D} {x : D.Z.ratPt} (I : r.GeneralChart h a D x)

/-- The local algebraic coframe underlying the centred analytic coordinates. -/
structure LogData where
  w : Fin (I.n + I.C.dim) → D.Z.X.Raw
  offset : Cn (I.n + I.C.dim)
  van : ∀ i ∈ normalAxes I.n I.C.dim, offset i = 0
  near : ∀ᶠ y in 𝓝 x, y ∈ logFrameLocus (Set.range D.w.hom)ᶜ w ∧
    logFrameCoords w y - offset = I.t y
end GeneralChart

namespace ChartLift
variable {r h D} {x : D.Z.ratPt} {p : ℤ} {b₁ l b₂ l₂ : ℕ}
    (C : r.ChartLift h D x p b₁ l) (C' : r.ChartLift h D x (p-1) b₂ l₂)

structure Logged where
  T : C.Patch C'
  data : (I₀ x).LogData
  locus : T.U ⊆ logFrameLocus Δ data.w
  coord : ∀ y ∈ T.U, logFrameCoords data.w y - data.offset = (I₀ x).t y

theorem logged_inside (hb : b₁ = (I₀ x).m.rankAtCenter (p+1))
    (hb' : b₂ = (I₀ x).m.rankAtCenter (p-1+1)) (hu : (I₀ x).RankBound (p+1))
    (hl : (I₀ x).RankBound p) (hd : (I₀ x).RankBound (p-1)) (d : (I₀ x).LogData)
    {W : Set D.Z.ratPt} (hW : W ∈ 𝓝 x) : ∃ N : C.Logged C', N.T.U ⊆ W := by
  obtain ⟨T,hT⟩ := C.patch_inside C' hb hb' hu hl hd (inter_mem hW d.near)
  exact ⟨⟨T,d,fun _ hy => (hT hy).2.1,fun _ hy => (hT hy).2.2⟩,fun _ hy => (hT hy).1⟩

namespace Logged
variable {C C'} (N : C.Logged C')
local notation "Eᵐ" => EuclideanSpace ℂ (Fin k₀)

abbrev X := C.quotient N.T.le N.T.fits
abbrev Y' := C'.quotient N.T.le N.T.fits'

theorem left : N.T.U ⊆ C.A.U := fun _ hy => (N.T.left.choose_spec.2 _ hy).1

theorem right : N.T.U ⊆ C'.A.U := fun _ hy => (N.T.right.choose_spec.2 _ hy).1

theorem source_weight : ∀ i, ZeroWeight (N.X.metricOn N.T.pos N.T.le Δ N.T.U (I₀ x).t)
    (flatColumn i) := by
  obtain ⟨B,hB,hc⟩ := N.T.left
  exact (C.weight_basis N.T.pos N.T.le N.T.fits N.T.op N.T.sub hB hc).choose

theorem target_weight :
    ∃ hu : ∀ i, ZeroWeight (N.Y'.metricOn N.T.pos N.T.le Δ N.T.U (I₀ x).t) (flatColumn i),
      ∀ y, ∀ hy : y ∈ N.T.U,
        Function.Bijective (weightMap (fun i ↦ (hu i).near (N.T.op.mem_nhds hy))) := by
  obtain ⟨B,hB,hc⟩ := N.T.right
  exact C'.weight_basis N.T.pos N.T.le N.T.fits' N.T.op N.T.sub hB hc

/-- There are no metric bounds, weight generators or matrices among the
inputs. Both the source and target are sheaf quotients on the resolution. -/
def chart : WeightChart Δ (r.generalGrade h D p) (r.generalGrade h D (p-1)) Eᵐ Eᵐ where
  U := N.T.U
  op := N.T.op
  r := l
  t := l₂
  n := (I₀ x).n + (I₀ x).C.dim
  w := N.data.w
  locus := N.locus
  u := C.A.column
  v := C'.A.column
  ru j _ hy := C.A.column_reg j (N.left hy)
  rv i _ hy := C'.A.column_reg i (N.right hy)
  bu y hy := C.A.basis y (N.left hy)
  bv y hy := C'.A.basis y (N.right hy)
  m := N.X.metricOn N.T.pos N.T.le Δ N.T.U (I₀ x).t
  l := N.Y'.metricOn N.T.pos N.T.le Δ N.T.U (I₀ x).t
  hm := N.source_weight
  hl := N.target_weight.choose
  hb := N.target_weight.choose_spec
  A i q := N.X.matrix N.Y' N.T.pos N.T.le N.data.offset i ((I₀ x).t q.val.val)
  growth := C.growth C' N.T.pos N.T.le N.T.fits N.T.fits' N.T.sub N.data.offset

theorem chart_mem : x ∈ N.chart.U := N.T.mem

theorem coeff_on_interior (q : OffOn Δ N.chart.U) (j : Fin l) (i : Fin l₂)
    (k : Fin ((I₀ x).n + (I₀ x).C.dim)) :
    N.chart.coeff (𝒜).snc j i k q.val.val =
    N.X.matrix N.Y' N.T.pos N.T.le N.data.offset k
      (logFrameCoords N.data.w q.val.val - N.data.offset) (Pi.single j 1) i := by
  rw [N.coord q.val.val q.property]
  exact N.chart.coeff_apply (𝒜).snc q j i k
end Logged
end ChartLift

#print axioms ChartLift.logged_inside
#print axioms ChartLift.Logged.chart
#print axioms ChartLift.Logged.coeff_on_interior
end SelectedFrame.Restriction
end Positive.Active
end
