import DengGradeLog

/-! # The chosen resolved charts carry their actual logarithmic coframes

Tangential coordinates are units of the raw ring, even when their centred
analytic coordinates vanish. Only the tangential part is translated. -/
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

omit [IsOpenImmersion j.hom] in
theorem logData_of_raw (hI : I.RawAt) : Nonempty I.LogData := by
  obtain ⟨w,hw,hn,ht⟩ := hI
  refine ⟨⟨w,Fin.append (0 : Cn I.n) (I.C.e x).2,?_,?_⟩⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    rw [Fin.append_left]; rfl
  · filter_upwards [I.C.open_patch.mem_nhds I.C.mem_patch] with z hz
    refine ⟨hw hz,?_⟩
    funext i
    cases i using Fin.addCases with
    | left i =>
      simp only [Pi.sub_apply,logFrameCoords,Fin.append_left,Pi.zero_apply,sub_zero,
        t,crossingCoord,Mixed.join,hn]
    | right i =>
      simp only [Pi.sub_apply,logFrameCoords,Fin.append_right,t,crossingCoord,Mixed.join,ht]
end GeneralChart

def generalLogData (x : D.Z.ratPt) : (I₀ x).LogData :=
  Classical.choice ((I₀ x).logData_of_raw (r.generalChart_raw h D x))

/-- No choice of a local logarithmic coframe remains as an input. -/
theorem exists_generalLogged (x : D.Z.ratPt) (p : ℤ) (hu : (I₀ x).RankBound (p+1))
    (hl : (I₀ x).RankBound p) (hd : (I₀ x).RankBound (p-1))
    {W : Set D.Z.ratPt} (hW : W ∈ 𝓝 x) :
    ∃ N : (r.chartLift h D x p hu hl).Logged
      (r.chartLift h D x (p-1) (by rw [sub_add_cancel]; exact hl) hd), N.T.U ⊆ W := by
  exact ChartLift.logged_inside _ _ rfl rfl hu hl hd (r.generalLogData h D x) hW

#print axioms GeneralChart.logData_of_raw
#print axioms generalLogData
#print axioms exists_generalLogged
end SelectedFrame.Restriction
end Positive.Active
end
