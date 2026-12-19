import DengGramStalk

/-! # The quotient form in the columns of a marked box

Specialize the marked box computation to the actual glued lattice. -/
noncomputable section
open Filter Topology Metric Module AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open scoped Classical TensorProduct InnerProductSpace
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 650000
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
open Deng.BlockRead Deng.SatSingular Deng.SatSingular.GramTransition Deng.SatSingular.GramPolar
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 650000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true

/-- Identify the two chart opens before working with the stalks. -/
theorem generalSystem_mem_iff (i y : D.Z.ratPt) :
    y ∈ ((𝒜).chart i).U ↔ y ∈ (I₀ i).C.patch := Iff.rfl

namespace ChartLift
attribute [local irreducible] generalChart generalSystem
variable {r h D} {i y : D.Z.ratPt} {p : ℤ} {b₁ l b₂ l₂ : ℕ}
    (C : r.ChartLift h D i p b₁ l)

/-- The only chart information used here is `Fits` for the two filtration
steps. The computation does not use the next lower arrow. -/
theorem inner_quotient {δ : ℝ} (hle : δ ≤ (I₀ i).C.radius) (hf : C.Fits δ) (hδ : 0 < δ)
    (hy : y.val.support ∉ Δ) (hi : y ∈ (I₀ i).zone δ)
    (B : Basis (Fin l) ((HolSheaf D.Z.ratPt) y) (r.generalGrade h D p y))
    (hB : ∀ j, B j = C.A.column j y) (v w : r.generalGrade h D p y) :
    let I := I₀ i
    let m := r.markedModel h ((finBasis ℂ E₀).equivFun.symm : Cn k₀ ≃ₗ[ℂ] E₀) I.m.u
    let A := basisEval (fibreEval y) B
      (fun j ↦ (C.quotient hle hf).readAt hδ hle (I.t y) (Pi.single j 1))
    r.generalGradeGram h D p hy v w =
      (sg p : ℂ) * m.h (A v) (A w) := by
  intro I m A
  have ht : I.t y ∈ sncBox (normalAxes I.n I.C.dim) δ :=
    I.zone_off (Set.Subset.refl _) ⟨⟨y,hy⟩,hi⟩
  have hx : I.point (I.t y) = y := I.point_coord hi.1
  have hp := (hf (I.t y) ht).2.1
  rw [hx] at hp
  have hv (j : Fin l) : (C.quotient hle hf).v j (I.t y) = C.vec j y := congrArg (C.vec j) hx
  have h₁ := (C.quotient hle hf).inner_stalk (𝒜) i ⟨y,hy⟩
    (P₁ := r.generalFibreStep h D (p+1)) (P₂ := r.generalFibreStep h D p)
    (r.generalFlag_succ h D p) hδ hle (t := I.t y) ht
  have h₂ := h₁ ((r.generalSystem_mem_iff h D i y).mpr hi.1) (r.generalSystem_norm h D i y) hp
  delta generalGrade generalFlag generalWeightBundle at B v w
  have h₂B := h₂ B
  have h₃ := h₂B (fun j ↦ C.A.v j y)
  have h₄ := h₃ hB
  have hm := h₄ hv v w
  delta generalGradeGram
  exact hm

#print axioms inner_quotient
namespace Logged
variable {C} {C' : r.ChartLift h D i (p-1) b₂ l₂} (N : C.Logged C')

/-- Principal branch, in the very same basis as the logarithmic arrow. -/
theorem inner_marked (hy : y.val.support ∉ Δ) (hi : y ∈ N.chart.U)
    (v w : r.generalGrade h D p y) :
    r.generalGradeGram h D p hy v w =
      (sg p : ℂ) * (r.markedModel h ((finBasis ℂ E₀).equivFun.symm : Cn k₀ ≃ₗ[ℂ] E₀) (I₀ i).m.u).h
        ((N.marked hy hi).sourceEval v) ((N.marked hy hi).sourceEval w) := by
  have he := N.marked_coord hy hi hi
  unfold BoxMarking.MatrixAt.sourceEval BoxMarking.MatrixAt.source
  rw [he]
  exact C.inner_quotient N.T.le N.T.fits N.T.pos hy (N.T.sub hi)
    (N.chart.bu y hi).choose (N.chart.bu y hi).choose_spec v w
end Logged
end ChartLift

#print axioms ChartLift.Logged.inner_marked

end SelectedFrame.Restriction
end Positive.Active
end
