import DengGradeActive
import DengOrdinaryFibre

/-! # Horizontal reading of the selected-boundary differential

For any local frame at an interior point the actual two graded stalks
span the two graded spaces of a single horizontal period germ. The
semilinear contraction works on every source germ, not only on a basis. -/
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

abbrev gradeMark := (N₁ i).marked hx hi

local notation "M₁" => r.gradeMark h D p hu hl hd hx hi

theorem gradePeriod (hw : x ∈ logFrameLocus Δ w) :
    ∃ χ : Cn e → D.Z.ratPt, HolAt χ (logFrameCoords w x) ∧
      χ ∘ logFrameCoords w =ᶠ[𝓝 x] id ∧ logFrameCoords w ∘ χ =ᶠ[𝓝 (logFrameCoords w x)] id ∧
      let Φ := (M₁).mark.periodAt ((M₁).coord x) ∘ ((M₁).coord ∘ χ)
      let q := logFrameCoords w x
      HAt Φ q ∧ Submodule.span ℂ (Set.range (M₁).sourceEval) = (Φ q).grade p ∧
      Submodule.span ℂ (Set.range (M₁).targetEval) = (Φ q).grade (p-1) ∧
      ∀ v : Cn e, ∃ d : ((r.generalGrade h D (p-1)).tensor Λ) x →ₛₗ[fibreEval x] Cn k₀,
        ∀ u : r.generalGrade h D p x,
          d ((L₁).small.glue x u) = lowering Φ q v ((M₁).sourceEval u) :=
  BoxMarking.MatrixAt.contracted_period (r := r) (h := h)
    (a := (finBasis ℂ E₀).equivFun.symm) (p := p) (Z := D.Z) (D := d₁) (E := Δ)
    (P₁ := r.generalGrade h D p) (B₁ := r.generalGrade h D (p-1)) (x := x) (hx := hx)
    (s := D.active_subset_w) (i := i) (hi := hi)
    (hc := r.gradeChart_cover h D p hu hl hd) (ho := r.gradeChart_compatible h D p hu hl hd)
    (hv := (WeightChart.target_vb (T₁) (r.gradeChart_cover h D p hu hl hd)).tensor
      (logPull_vb (𝒜).snc)) D.active_snc (𝒜).snc (T₁) (L₁) (M₁) hw

#print axioms gradeMark
#print axioms gradePeriod
end SelectedFrame.Restriction
end Positive.Active
end
