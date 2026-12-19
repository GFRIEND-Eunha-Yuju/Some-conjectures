import DengGramPolar
import DengGradeGerm

/-! # The quotient metric and the period derivative have a common chart

The form used here is the one computed by the quotient Hilbert space on
all ordinary fibres. It is not a Hermitian form chosen after the germ.
The fixed-log lift and the principal-branch readout need not agree; their
signed polarizations agree by transport.
-/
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
set_option synthInstance.maxHeartbeats 240000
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
open Q478.Twelve.PolarizedDifferential Deng.BlockRead Deng.AlgebraicBlocks
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
set_option maxRecDepth 4096
set_option autoImplicit false

open LocalFrames Deng.GradedFrame
variable {Y U : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : U ⟶ P.O} {d₀ : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) d₀)

local notation "k₀" => finrank ℂ E₀
local notation "Δ" => (Set.range D.w.hom)ᶜ
local notation "𝒜" => r.generalSystem h D
local notation "I₀" => r.generalChart h D
set_option maxHeartbeats 900000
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
local notation "L₁" => r.gradeActive h D p hu hl hd
open Q478.Twelve.PolarizedDifferential
local notation "Λ" => RingSh.Map.pullMod (D.Z.π.anHolMap cxPt) (logCotangent D.Z.π d₁)
variable {i x : D.Z.ratPt} (hx : x.val.support ∉ (Set.range D.w.hom)ᶜ)
    (hi : x ∈ (r.gradeChart h D p hu hl hd i).U)
    {e : ℕ} {w : Fin e → D.Z.X.Raw}

local notation "M₁" => r.gradeMark h D p hu hl hd (i := i) (x := x) hx hi


open Deng.SatSingular Deng.SatSingular.GramTransition
local notation "a₀" => (LinearEquiv.symm (Basis.equivFun (finBasis ℂ E₀)) : Cn k₀ ≃ₗ[ℂ] E₀)
local notation "G₁" => r.generalGrade h D p
local notation "B₁" => r.generalGrade h D (p-1)
local notation "M₀" => r.markedModel h a₀
set_option maxHeartbeats 1600000

include hx in
/-- The comparison built from the actual quotient metric requires no
choice of a moving marking, or of a metric comparison on the overlap. -/
theorem gradeMetric_at :
    MarkedAt (Y := D.Z) (K := logCotangent D.Z.π d₁) (P := G₁) (B := B₁)
      (M₀) (E := Δ) ⟨x,hx⟩ p (L₁).small.glue
        (fun y ↦ r.generalGradeGram h D p y.property) := by
  refine r.gradeGerm_of_pair h D p hu hl hd (i := x) (x := x) hx (N₁ x).chart_mem
    (fun _ hy ↦ r.generalGradeGram h D p hy) ?_
  intro y hy hiy v w
  exact (N₁ x).inner_marked hy hiy v w

#print axioms gradeMetric_at
end SelectedFrame.Restriction
end Positive.Active
end
