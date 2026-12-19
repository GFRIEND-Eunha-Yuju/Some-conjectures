import DengWindowTransport
import DengWindowProjection
import DengWindowFull
import DengGradeContract

/-! # Actual period contractions on the assembled active window

Every successor, including the whole last filtration step, is read through
the canonical surjective projection. No contraction on the artificially
truncated bottom is asserted here. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard OAI.NumberTheory.Vojta.Geometry
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 650000

open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open CategoryTheory.Limits Bridge434.Cech Bridge434.Jac OAI.NumberTheory.EffectiveVojta
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames
open scoped TensorProduct
namespace Positive.Active.Deng.BlockRead
open AlgebraicBlocks SelectedFrame.SectionModel.Consecutive
section
variable {Y : SchFT ℂ} {n : ℕ} {D E : Set Y.X} {W : Type} [NormedAddCommGroup W]
    [NormedSpace ℂ W] [FiniteDimensional ℂ W] {U : Type} (m : U → Model W)
    (T : AnalyticFlag Y n) (x : Y.ratPt) (p : ℤ)

def GradedChart (P B : ModSh.{0,0,0} (HolSheaf Y.ratPt))
    (d : P.Hom (B.tensor ((Y.π.anHolMap cxPt).pullMod (logCotangent Y.π D)))) : Prop :=
  ∃ (r : ℕ) (q : Y.ratPt → Cn r) (w : U) (Φ : Cn r → Flag (m w))
    (a : P x →ₛₗ[fibreEval x] W), HolIsoAt q x ∧
    ContractAt (Y := Y) (K := logCotangent Y.π D) (P := P) (B := B)
      (x := x) Φ (q x) p a d

def ChartContraction (d : T.Arrows D) (i : Fin (n+2)) : Prop :=
  ∃ (r : ℕ) (q : Y.ratPt → Cn r) (w : U) (Φ : Cn r → Flag (m w))
    (a : T.block i x →ₛₗ[fibreEval x] W), HolIsoAt q x ∧
    ContractAt (Y := Y) (K := logCotangent Y.π D) (P := T.block i) (B := T.block (prev i))
      (x := x) Φ (q x) p a (outgoing T.block (fun j ↦ (d j).glue) i)

variable (s : D ⊆ E) (R S : Fin (n+1) → ModSh.{0,0,0} (HolSheaf Y.ratPt))
    (src : ∀ i : Fin (n+1), (T.block i.succ).Hom (R i))
    (dst : ∀ i : Fin (n+1), T.block i.castSucc = S i) (t : Maps R S E)
    (u : ∀ i, ActiveLift (Y := Y) (P := R i) (B := S i) s (t i))
local notation "L₀" => combine s R S T src dst t u

theorem ChartContraction.successor (i : Fin (n+1)) (hs : Function.Surjective (src i x))
    (hc : GradedChart (Y := Y) (D := D) m x p (R i) (S i) (u i).small.glue) :
    ChartContraction m T x p (ActiveLift.smallArrows (T := T) (θ := (L₀).full) s (L₀).lifts)
      i.succ :=
  ContractAt.chart_assembled (Y := Y) (x := x) (R := R) (S := S) (T := T)
    s src dst t u m p i hs hc
end
#print axioms ChartContraction.successor
end Positive.Active.Deng.BlockRead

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



include hx in
theorem gradeChart_contraction :
    GradedChart (Y := D.Z) (D := d₁)
      (r.markedModel h ((finBasis ℂ E₀).equivFun.symm : Cn k₀ ≃ₗ[ℂ] E₀)) x p
      (r.generalGrade h D p) (r.generalGrade h D (p-1)) (L₁).small.glue :=
  r.gradeContract_at h D p hu hl hd hx

#print axioms gradeChart_contraction
end SelectedFrame.Restriction
end Positive.Active

namespace Positive.Active.SelectedFrame.SectionModel
open Deng Deng.AlgebraicBlocks Deng.BlockRead Higgs PathGeneration.LocalSystem OrderComparison Restriction
attribute [local instance] discreteGL discreteGL_spec SheetModel.integral SheetModel.smooth
  SheetModel.proj WindowCompletion.inc FinitePatch.et FinitePatch.inc FinitePatch.sm
  SelectedFrame.Restriction.top
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {I : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag I)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag I) x}
  {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
  {F : SelectedFrame G H L f P} {l : ℕ} (X : F.SectionModel (l+1))
  {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] E} (h : PureFrameGrading.Compatible b G F.A F.q)
  (j : ℤ) (hb : X.WeightBounds h j) (ht : X.WeightTop h j)
local notation "Z₁" => X.T.B.Z
local notation "D₁" => X.T.B.boundary.divisor
local notation "Δ₁" => (Set.range X.T.B.w.hom)ᶜ
local notation "T₀" => X.weightFlag h j hb ht

local notation "𝒢" => X.r.generalGrade h X.T.B
set_option backward.isDefEq.respectTransparency true
open Module
local notation "E₀" => (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀)
local notation "k₀" => finrank ℂ E₀
local notation "a₀" => (LinearEquiv.symm (Basis.equivFun (finBasis ℂ E₀)) : Cn k₀ ≃ₗ[ℂ] E₀)
local notation "M₀" => X.r.markedModel h a₀
local notation "θ₀" => X.windowActive h j hb ht
local notation "K₀" => logCotangent X.T.B.Z.π D₁
variable {x : X.T.B.Z.ratPt}

set_option maxHeartbeats 950000
attribute [local irreducible] Restriction.generalChart Restriction.generalSystem

/-- Eliminate the assembled pair before taking either dependent projection. -/
theorem windowPair_induction (P₀ : Consecutive.LiftedArrows X.windowSubset (T₀) → Prop)
    (ha : P₀ (Consecutive.combine (Z := Z₁) (n := l) (D := D₁) (E := Δ₁) X.windowSubset
      (fun i ↦ (𝒢) (j + (i.succ.val : ℤ))) (fun i ↦ (𝒢) (j + (i.succ.val : ℤ) - 1))
      (T₀) (X.srcFamily h j hb ht) (X.weight_target h j hb ht)
      (X.windowGradeArrows h j hb ht) (X.windowGradeLifts h j hb ht))) :
    P₀ (X.windowPair h j hb ht) := by
  delta windowPair
  with_reducible exact ha

#print axioms windowPair_induction
/-- Pull the chart on the projected grade back to the actual active
window. The grade and assembly are elaborated independently. -/
theorem windowContract_at (hx : x.val.support ∉ (Set.range X.T.B.w.hom)ᶜ) (i : Fin (l+1)) :
    ChartContraction (Y := Z₁) (D := D₁) (W := Cn k₀) (U := X.r.V)
      (M₀) (T₀) x (j + (i.succ.val : ℤ)) (θ₀) i.succ := by
  refine X.windowPair_induction h j hb ht (fun L ↦
    ChartContraction (Y := Z₁) (D := D₁) (W := Cn k₀) (U := X.r.V)
      (M₀) (T₀) x (j + (i.succ.val : ℤ)) (ActiveLift.smallArrows (T := T₀)
        (θ := L.full) X.windowSubset L.lifts) i.succ) ?_
  have hc := X.r.gradeChart_contraction h X.T.B (j + (i.succ.val : ℤ))
    (X.weight_upper h j hb ht i.succ) (X.weight_bound h j hb i.succ)
    (X.weight_lower h j hb i) (x := x) hx
  have lift := ChartContraction.successor (Y := Z₁) (n := l) (D := D₁) (E := Δ₁)
    (W := Cn k₀) (U := X.r.V) (M₀) (T₀) x (j + (i.succ.val : ℤ)) X.windowSubset
    (fun i ↦ (𝒢) (j + (i.succ.val : ℤ))) (fun i ↦ (𝒢) (j + (i.succ.val : ℤ) - 1))
    (X.srcFamily h j hb ht) (X.weight_target h j hb ht)
    (X.windowGradeArrows h j hb ht) (X.windowGradeLifts h j hb ht) i
    (X.srcFamily_onto h j hb ht i x)
  have result := lift hc
  exact result

#print axioms windowContract_at
end Positive.Active.SelectedFrame.SectionModel
end
