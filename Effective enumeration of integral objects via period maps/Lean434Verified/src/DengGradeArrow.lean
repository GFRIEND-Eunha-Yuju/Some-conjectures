import DengMatrixEntry
import DengGradeChoose
import DengGradeTransition

/-! # The differential on consecutive prolongation quotients

On the actual resolved sheet, three adjacent limiting rank bounds suffice.
The source and target, coframes and matrices are constructed, and the
glued arrow is checked against the differential in every interior frame. -/
noncomputable section
open Filter Topology Metric Module AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open scoped Classical TensorProduct
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency true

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
set_option synthInstance.maxHeartbeats 180000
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
set_option maxHeartbeats 520000
set_option maxRecDepth 4096
open Deng.BlockRead
open Deng.AlgebraicBlocks OAI.NumberTheory.Transcendence.PeriodRelations.Picard
set_option autoImplicit false
variable (p : ℤ)
variable (hu : ∀ x : D.Z.ratPt, (r.generalChart h D x).RankBound (p+1))
    (hl : ∀ x : D.Z.ratPt, (r.generalChart h D x).RankBound p)
    (hd : ∀ x : D.Z.ratPt, (r.generalChart h D x).RankBound (p-1))


def gradeLogged (x : D.Z.ratPt) :=
  (r.exists_generalLogged h D x p (hu x) (hl x) (hd x) (W := Set.univ) univ_mem).choose

local notation "N₁" => r.gradeLogged h D p hu hl hd
local notation "Eᵐ" => EuclideanSpace ℂ (Fin k₀)
local notation "Ω" => RingSh.Map.pullMod (D.Z.π.anHolMap cxPt) (logCotangent D.Z.π Δ)

abbrev gradeChart (x : D.Z.ratPt) :
    WeightChart Δ (r.generalGrade h D p) (r.generalGrade h D (p-1)) Eᵐ Eᵐ := (N₁ x).chart

local notation "T₁" => r.gradeChart h D p hu hl hd

theorem gradeChart_cover (y : D.Z.ratPt) : ∃ i, y ∈ (T₁ i).U := ⟨y,(N₁ y).chart_mem⟩

theorem gradeChart_compatible : LocalMatrix.Compatible (fun i => (N₁ i).chart.matrix (𝒜).snc) Δ :=
  BoxMarking.MatrixAt.compatible_of_quotients (r := r) (h := h)
    (a := (finBasis ℂ E₀).equivFun.symm) (p := p) (𝒜).snc (fun i => (N₁ i).chart)
    (fun _ hy i hi => (N₁ i).marked hy hi)
    (fun _ hy i j hi hj => (N₁ i).marked_overlap (N₁ j) hy hi hj)

/-- The source is the quotient of the actual nested subsheaves. In particular
there is no independently specified comparison map on the boundary. -/
def gradeArrow : LocalArrow (r.generalGrade h D p) ((r.generalGrade h D (p-1)).tensor Ω) :=
  LocalMatrix.arrow (fun i => (T₁ i).matrix (𝒜).snc) (𝒜).snc
    ((WeightChart.target_vb (T₁) (r.gradeChart_cover h D p hu hl hd)).tensor (logPull_vb (𝒜).snc))
    (r.gradeChart_cover h D p hu hl hd) (r.gradeChart_compatible h D p hu hl hd)

theorem gradeArrow_entry (i : D.Z.ratPt) (u : OffOn Δ (T₁ i).U)
    (B : Basis (Fin (T₁ i).t) ((HolSheaf D.Z.ratPt) u.val.val) (r.generalGrade h D (p-1) u.val.val))
    (he : ∀ k, B k = (T₁ i).v k u.val.val) (j : Fin (T₁ i).r) (k l) :
    logEntry (𝒜).snc ((T₁ i).locus u.property).2 B
      ((r.gradeArrow h D p hu hl hd).glue u.val.val ((T₁ i).u j u.val.val)) k l =
      (T₁ i).A l u (Pi.single j 1) k :=
  WeightChart.matrixArrow_entry (𝒜).snc (T₁) (r.gradeChart_cover h D p hu hl hd)
    (r.gradeChart_compatible h D p hu hl hd) i u B he j k l

#print axioms gradeLogged
#print axioms gradeChart_compatible
#print axioms gradeArrow
#print axioms gradeArrow_entry
end SelectedFrame.Restriction
end Positive.Active
end
