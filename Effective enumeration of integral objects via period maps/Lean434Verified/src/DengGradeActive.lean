import DengGradeArrow
import DengActiveLift
import DengActiveDivides

/-! # The actual logarithmic differential for the selected meridians

The centred coframes detect every omitted axis. Divisibility of the analytic
germs gives a unique smaller-boundary map. Its inclusion is the glued map of
full-boundary matrices on the whole space, including the crossing points. -/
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
open Deng.AlgebraicBlocks OAI.NumberTheory.Transcendence.PeriodRelations.Picard
set_option autoImplicit false
variable (p : ℤ)
variable (hu : ∀ x : D.Z.ratPt, (r.generalChart h D x).RankBound (p+1))
    (hl : ∀ x : D.Z.ratPt, (r.generalChart h D x).RankBound p)
    (hd : ∀ x : D.Z.ratPt, (r.generalChart h D x).RankBound (p-1))



local notation "N₁" => r.gradeLogged h D p hu hl hd
local notation "T₁" => r.gradeChart h D p hu hl hd
local notation "d₁" => D.boundary.divisor
local notation "t₁" => r.gradeArrow h D p hu hl hd

def gradeActive : ActiveLift (Y := D.Z) (D := d₁) (E := Δ)
    (P := r.generalGrade h D p) (B := r.generalGrade h D (p-1)) D.active_subset_w (t₁) :=
  WeightChart.activeLift (Y := D.Z) (D := d₁) (E := Δ)
    (P := r.generalGrade h D p) (B := r.generalGrade h D (p-1))
    D.active_subset_w (𝒜).snc (T₁) (r.gradeChart_cover h D p hu hl hd)
    (r.gradeChart_compatible h D p hu hl hd) D.active_snc
    (fun x => (N₁ x).chart_mem) (fun x => (N₁ x).dividesAt)

local notation "L₁" => r.gradeActive h D p hu hl hd

theorem gradeActive_glue :
    (activeTensor (Y := D.Z) D.active_subset_w (r.generalGrade h D (p-1))).comp (L₁).small.glue =
      (t₁).glue := (L₁).lift

theorem gradeActive_entry (i : D.Z.ratPt) (u : OffOn Δ (T₁ i).U)
    (B : Basis (Fin (T₁ i).t) ((HolSheaf D.Z.ratPt) u.val.val) (r.generalGrade h D (p-1) u.val.val))
    (he : ∀ k, B k = (T₁ i).v k u.val.val) (j : Fin (T₁ i).r) (k l) :
    logEntry (𝒜).snc ((T₁ i).locus u.property).2 B
      (activeTensor (Y := D.Z) D.active_subset_w (r.generalGrade h D (p-1)) u.val.val
        ((L₁).small.glue u.val.val ((T₁ i).u j u.val.val))) k l =
      (T₁ i).A l u (Pi.single j 1) k := by
  have e := ActiveLift.apply (Y := D.Z) (D := d₁) (E := Δ) (P := r.generalGrade h D p)
    (B := r.generalGrade h D (p-1)) (t := t₁) D.active_subset_w (L₁) u.val.val ((T₁ i).u j u.val.val)
  exact (congrArg (fun v => logEntry (𝒜).snc ((T₁ i).locus u.property).2 B v k l) e).trans
    (r.gradeArrow_entry h D p hu hl hd i u B he j k l)

#print axioms gradeActive
#print axioms gradeActive_glue
#print axioms gradeActive_entry
end SelectedFrame.Restriction
end Positive.Active
end
