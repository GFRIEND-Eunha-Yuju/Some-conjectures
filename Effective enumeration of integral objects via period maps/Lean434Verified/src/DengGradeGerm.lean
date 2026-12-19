import DengGradeContract
import DengGradeSections
import DengMarkedAt

/-! # A single period chart for an actual prolonged quotient

The readout at the centre is the one used for the contraction. Away from
the centre, section representatives use a fixed logarithm, and their pairing
is compared to the one in principal coordinates by a polarization isometry.
No continuity is claimed for the principal branch. -/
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

namespace BoxMarking.MatrixAt
variable {r h a} {p : ℤ} {Z : SchFT ℂ} {E : Set Z.X}
    {P₁ B₁ : ModSh.{0,0,0} (HolSheaf Z.ratPt)}
    {V₁ V₂ : Type} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℂ V₂]
    {C : WeightChart E P₁ B₁ V₁ V₂} {x : Z.ratPt}
    {hx : x.val.support ∉ E} {hi : x ∈ C.U} (N : MatrixAt r h a p C hx hi)
    {e : ℕ} {q : Z.ratPt → Cn e} {χ : Cn e → Z.ratPt}

open Deng.SatSingular Deng.SatSingular.GramTransition

/-- The chosen lift of the coordinate chart is the one used to contract.
The prescription is pointwise on the complement, not on a smaller boundary. -/
theorem marked_of_metric {K : ModSh.{0,0,0} Z.X.𝒪}
    (t : P₁.Hom (B₁.tensor ((Z.π.anHolMap cxPt).pullMod K)))
    (g : ∀ y : Z.ratPt, y.val.support ∉ E → P₁ y → P₁ y → ℂ)
    (hq : HolIsoAt q x) (hχ : HolAt χ (q x)) (hl : χ ∘ q =ᶠ[𝓝 x] id)
    (hc : ContractAt (Y := Z) (P := P₁) (B := B₁) (K := K) (x := x)
      (N.mark.periodAt (N.coord x) ∘ (N.coord ∘ χ)) (q x) p N.sourceEval t)
    (hg : ∀ (y : Z.ratPt) (hy : y.val.support ∉ E) (_ : y ∈ C.U) (v w : P₁ y),
      g y hy v w = (sg p : ℂ) * (r.markedModel h a N.mark.u).h (N.sectionEval y v) (N.sectionEval y w)) :
    MarkedAt (Y := Z) (K := K) (P := P₁) (B := B₁) (E := E)
      (r.markedModel h a) ⟨x,hx⟩ p t (fun y ↦ g y.val y.property) := by
  refine ⟨e, q, N.mark.u, N.mark.periodAt (N.coord x) ∘ (N.coord ∘ χ),
    N.sectionEval, hq, hq.holAt, ?_, N.lift_section (q := q) hχ hl, ?_⟩
  · rw [N.sectionEval_center]
    exact hc
  · filter_upwards [C.op.mem_nhds hi] with y hiy hy v w
    exact hg y hy hiy v w

#print axioms marked_of_metric
end BoxMarking.MatrixAt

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

/-- Comparison in one box, without changing the index of the chart. -/
theorem gradeFixed_pair {y : D.Z.ratPt} (hy : y.val.support ∉ Δ)
    (hiy : y ∈ (T₁ i).U) (v w : G₁ y) :
    let B := r.gradeMark h D p hu hl hd (i := i) (x := y) hy hiy
    (M₀ (I₀ i).m.u).h (B.sourceEval v) (B.sourceEval w) =
      (M₀ (I₀ i).m.u).h ((M₁).sectionEval y v) ((M₁).sectionEval y w) := by
  intro B
  let A := M₁
  have ht : A.coord y ∈ sncBox A.active A.δ := B.mem
  have he (t : G₁ y) : A.toPrincipal y (A.sectionEval y t) = B.sourceEval t :=
    r.gradeSection_transport h D p hu hl hd (i := i) (x := x) hx hi hy hiy t
  exact (congrArg₂ (fun c d ↦ (M₀ (I₀ i).m.u).h c d) (he v).symm (he w).symm).trans
    ((A.toPrincipal_carries ht).2 (A.sectionEval y v) (A.sectionEval y w))

include hx hi in
/-- It suffices to compute the prescribed form in the single principal
marking of this box. No other chart is needed, even for the pairing. -/
theorem gradeGerm_of_pair (g : ∀ y : D.Z.ratPt, y.val.support ∉ Δ → G₁ y → G₁ y → ℂ)
    (hg : ∀ (y : D.Z.ratPt) (hy : y.val.support ∉ Δ) (hiy : y ∈ (T₁ i).U) (v w : G₁ y),
      let B := r.gradeMark h D p hu hl hd (i := i) (x := y) hy hiy
      g y hy v w = (sg p : ℂ) * (M₀ (I₀ i).m.u).h (B.sourceEval v) (B.sourceEval w)) :
    MarkedAt (Y := D.Z) (K := logCotangent D.Z.π d₁) (P := G₁) (B := B₁)
      (M₀) (E := Δ) ⟨x,hx⟩ p (L₁).small.glue (fun y ↦ g y.val y.property) := by
  have hw := (T₁ i).locus hi
  refine (r.gradeContract h D p hu hl hd (i := i) (x := x) hx hi hw).elim ?_
  intro χ hc
  let N := M₁
  let q := logFrameCoords (T₁ i).w
  have hq : HolIsoAt q x := holIsoAt_logFrame _ hw
  refine BoxMarking.MatrixAt.marked_of_metric (r := r) (h := h) (a := a₀) (Z := D.Z)
    (E := Δ) (P₁ := G₁) («B₁» := B₁) (x := x) (p := p) (C := T₁ i) (hx := hx) (hi := hi)
    (K := logCotangent D.Z.π d₁) (q := q) (χ := χ) N (L₁).small.glue g hq hc.1 hc.2.1 hc.2.2.2 ?_
  intro y hy hiy v w
  exact (hg y hy hiy v w).trans (congrArg ((sg p : ℂ) * ·)
    (r.gradeFixed_pair h D p hu hl hd (i := i) (x := x) hx hi hy hiy v w))

#print axioms gradeFixed_pair
#print axioms gradeGerm_of_pair
end SelectedFrame.Restriction
end Positive.Active
end
