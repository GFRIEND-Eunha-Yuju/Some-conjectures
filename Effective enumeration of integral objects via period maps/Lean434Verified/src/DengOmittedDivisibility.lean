import DengOmittedGerm
import DengOmittedPatch

/-! # The actual logarithmic coefficient belongs to the principal ideal of an omitted branch. -/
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
open Deng.BlockRead OAI.NumberTheory.Transcendence.PeriodRelations.Picard

namespace ChartLift
variable {r h D} {x : D.Z.ratPt} {p : ℤ} {b₁ l b₂ l₂ : ℕ}
    (C : r.ChartLift h D x p b₁ l) (C' : r.ChartLift h D x (p-1) b₂ l₂)

namespace Logged
variable {C C'} (N : C.Logged C')

/-- This is a divisibility in the analytic local ring, not vanishing of a fibre value. -/
theorem coeff_dvd (j : Fin l) (u : Fin l₂) (i : Fin ((I₀ x).n + (I₀ x).C.dim))
    (hn : i ∈ normalAxes (I₀ x).n (I₀ x).C.dim) (hi : (I₀ x).m.transition i = 1) :
    (D.Z.π.anHolMap cxPt) x (N.data.w i x.val.support) ∣
      HolSheaf.germ (N.chart.coeff (𝒜).snc j u i) x := by
  have hw := (N.locus N.T.mem).1 i
  have e : (D.Z.π.anHolMap cxPt) x (N.data.w i x.val.support) =
      HolSheaf.germ (fun y => logFrameCoords N.data.w y i) x :=
    D.Z.π.anHolMap_apply (s := cxPt) (x := x) hw
  rw [e]
  exact germ_dvd_of_punct_bound (𝒜).snc (N.chart.hol (𝒜).snc j u i x N.chart_mem)
    (Scheme.Hom.regAt_eval (π := D.Z.π) (s := cxPt) (x := x) hw) (N.coeff_estimate j u i hn hi)

theorem coeff_dvd_omitted (j : Fin l) (u : Fin l₂) (i : Fin (I₀ x).n)
    (hi : ((I₀ x).ι i).val ∉ D.boundary.selected) :
    (D.Z.π.anHolMap cxPt) x (N.data.w (i.castAdd (I₀ x).C.dim) x.val.support) ∣
      HolSheaf.germ (N.chart.coeff (𝒜).snc j u (i.castAdd (I₀ x).C.dim)) x :=
  N.coeff_dvd j u _ (Mixed.normal_mem i) ((I₀ x).omitted_transition i hi)

#print axioms coeff_dvd
#print axioms coeff_dvd_omitted
end Logged
end ChartLift
end SelectedFrame.Restriction
end Positive.Active
end
