import DengGradePeriod
import DengFibreTransport

/-! # Fibrewise contraction on an actual prolongation quotient

The germ is induced from the marking of the chosen box. The chart can be
chosen at the point itself; no local differential matrix is an input. -/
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

local notation "M₁" => r.gradeMark h D p hu hl hd (i := i) (x := x) hx hi

theorem gradeContract (hw : x ∈ logFrameLocus Δ w) :
    ∃ χ : Cn e → D.Z.ratPt, HolAt χ (logFrameCoords w x) ∧
      χ ∘ logFrameCoords w =ᶠ[𝓝 x] id ∧ logFrameCoords w ∘ χ =ᶠ[𝓝 (logFrameCoords w x)] id ∧
      let Φ := (M₁).mark.periodAt ((M₁).coord x) ∘ ((M₁).coord ∘ χ)
      ContractAt (Y := D.Z) (K := logCotangent D.Z.π d₁) (x := x)
        (P := r.generalGrade h D p) (B := r.generalGrade h D (p-1))
        Φ (logFrameCoords w x) p (M₁).sourceEval (L₁).small.glue := by
  exact Exists.imp (fun χ hχ ↦
    ⟨hχ.1,hχ.2.1,hχ.2.2.1,hχ.2.2.2.1,hχ.2.2.2.2.1,hχ.2.2.2.2.2.2⟩)
    (r.gradePeriod h D p hu hl hd (i := i) (x := x) hx hi hw)

include hx in
/-- The period chart and the full graded span exist on the ordinary locus. -/
theorem gradeContract_at :
    ∃ (d : ℕ) (q : D.Z.ratPt → Cn d) (u : r.V)
      (Φ : Cn d → Flag (r.markedModel h ((finBasis ℂ E₀).equivFun.symm : Cn k₀ ≃ₗ[ℂ] E₀) u))
      (a : r.generalGrade h D p x →ₛₗ[fibreEval x] Cn k₀),
      HolIsoAt q x ∧ ContractAt (Y := D.Z) (K := logCotangent D.Z.π d₁) (x := x)
        (P := r.generalGrade h D p) (B := r.generalGrade h D (p-1)) Φ (q x) p a (L₁).small.glue := by
  have hr := (N₁ x).chart_mem
  have hw := (T₁ x).locus hr
  refine (r.gradeContract h D p hu hl hd (i := x) (x := x) hx hr hw).elim ?_
  intro χ hc
  let N := r.gradeMark h D p hu hl hd (i := x) (x := x) hx hr
  exact ⟨(T₁ x).n,logFrameCoords (T₁ x).w,N.mark.u,
    N.mark.periodAt (N.coord x) ∘ (N.coord ∘ χ),N.sourceEval,holIsoAt_logFrame _ hw,hc.2.2.2⟩

#print axioms gradeContract
#print axioms gradeContract_at
end SelectedFrame.Restriction
end Positive.Active
end
