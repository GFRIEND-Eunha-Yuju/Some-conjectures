import DengFactorArrow

/-! # Window assembly from consecutive graded differentials

The target change uses the equality of the actual quotient sheaves. No
isomorphism between the final step and its quotient is presumed. Factoring
arrows can be done before the final projection, so the logarithmic test
only has to be performed on the original quotient frames. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Function Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 350000

open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry.Volume
open CategoryTheory.Limits Bridge434.Cech Bridge434.Jac OAI.NumberTheory.EffectiveVojta
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames
namespace Positive.Active.SelectedFrame.SectionModel
open Deng Higgs PathGeneration.LocalSystem OrderComparison Restriction Deng.TorsionDet
  Deng.MetricCocycle Deng.AlgebraicBlocks Deng.AlgebraicBlocks.VBAlgebraize
  Deng.AlgebraicBlocks.FinitePresent Deng.GradedFrame
open scoped TensorProduct

namespace Consecutive
variable {Z : SchFT ℂ} {n : ℕ}
variable (R S : Fin (n+1) → ModSh.{0,0,0} (HolSheaf Z.ratPt)) (D : Set Z.X)
local notation "Ω" => RingSh.Map.pullMod (Z.π.anHolMap cxPt) (logCotangent Z.π D)

abbrev Maps := ∀ i : Fin (n+1), LocalArrow (R i) ((S i).tensor Ω)
variable (T : AnalyticFlag Z n) (src : ∀ i : Fin (n+1), (T.block i.succ).Hom (R i))
    (dst : ∀ i : Fin (n+1), T.block i.castSucc = S i)

def assemble (src : ∀ i : Fin (n+1), (T.block i.succ).Hom (R i))
    (dst : ∀ i : Fin (n+1), T.block i.castSucc = S i)
    (t : Maps R S D) : T.Arrows D := fun i =>
  ((t i).precompose (src i)).retarget (congrArg (fun N => ModSh.tensor N Ω) (dst i))

theorem assemble_glue (t : Maps R S D) (i : Fin (n+1)) :
    HEq (assemble R S D T src dst t i).glue ((t i).glue.comp (src i)) := by
  have he := ((t i).precompose (src i)).retarget_glue
    (congrArg (fun N => ModSh.tensor N Ω) (dst i))
  refine he.trans (heq_of_eq ?_)
  exact ModSh.Hom.ext (funext fun x => LinearMap.ext fun y => (t i).precompose_glue (src i) x y)

variable {E : Set Z.X}
abbrev Change (E : Set Z.X) := ∀ i, ((S i).tensor
    ((Z.π.anHolMap cxPt).pullMod (logCotangent Z.π E))).Hom ((S i).tensor Ω)
variable (t : Maps R S D) (ι : Change S D E)
    (hi : ∀ i x, Function.Injective (ι i x)) (hr : ∀ i, (t i).glue.range ≤ (ι i).range)

def descend (hi : ∀ i x, Function.Injective (ι i x)) (hr : ∀ i, (t i).glue.range ≤ (ι i).range) :
    Maps R S E := fun i => (t i).factor (ι i) (hi i) (hr i)

theorem descend_glue (i : Fin (n+1)) :
    (ι i).comp (descend R S D t ι hi hr i).glue = (t i).glue :=
  (t i).factor_glue (ι i) (hi i) (hr i)

theorem descend_unique (u : Maps R S E) :
    (∀ i, (ι i).comp (u i).glue = (t i).glue) ↔
    ∀ i, (u i).glue = (descend R S D t ι hi hr i).glue :=
  forall_congr' fun i => (t i).factor_iff (ι i) (hi i) (hr i) _

#print axioms assemble_glue
#print axioms descend_glue
#print axioms descend_unique
end Consecutive
attribute [local instance] discreteGL discreteGL_spec SheetModel.integral SheetModel.smooth
  SheetModel.proj WindowCompletion.inc FinitePatch.et FinitePatch.inc FinitePatch.sm
  SelectedFrame.Restriction.top
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 650000
set_option maxHeartbeats 850000
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {I : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag I)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag I) x}
  {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
  {F : SelectedFrame G H L f P} {l : ℕ} (X : F.SectionModel (l+1))
  {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] E} (h : PureFrameGrading.Compatible b G F.A F.q) {n : ℕ}
local notation "Z₁" => X.T.B.Z
local notation "D₁" => X.T.B.boundary.divisor
local notation "K₁" => logCotangent X.T.B.Z.π D₁
local notation "φ₁" => X.T.B.Z.π.anHolMap cxPt

set_option maxHeartbeats 2100000
set_option maxRecDepth 4096
local notation "𝒞" => X.r.generalChart h X.T.B
local notation "𝒢" => X.r.generalGrade h X.T.B
variable (j : ℤ) (hb : X.WeightBounds h j) (ht : X.WeightTop h j)
local notation "T₀" => X.weightFlag h j hb ht

local notation "ℓ" => Fin (l+1)

variable (Δ₀ : Set X.T.B.Z.X)
abbrev windowR (i : ℓ) := (𝒢) (j + (i.succ.val : ℤ))
abbrev windowS (i : ℓ) := (𝒢) (j + (i.succ.val : ℤ) - 1)
abbrev WindowMaps := Consecutive.Maps (Z := X.T.B.Z) (n := l)
  (fun i => (𝒢) (j + (i.succ.val : ℤ))) (fun i => (𝒢) (j + (i.succ.val : ℤ) - 1)) Δ₀

set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency true

def srcFamily (i : Fin (l+1)) : ((T₀).block i.succ).Hom ((𝒢) (j + (i.succ.val : ℤ))) :=
  X.weightSource h j hb ht i.succ

def windowArrows :=
  Consecutive.assemble (Z := X.T.B.Z) (n := l)
    (fun i => (𝒢) (j + (i.succ.val : ℤ))) (fun i => (𝒢) (j + (i.succ.val : ℤ) - 1)) Δ₀
    (X.weightFlag h j hb ht) (X.srcFamily h j hb ht) (X.weight_target h j hb ht)

/-- The gluing identity specialized to the actual weight window. -/
def windowArrows_glue :=
  Consecutive.assemble_glue (Z := X.T.B.Z) (n := l)
    (fun i => (𝒢) (j + (i.succ.val : ℤ))) (fun i => (𝒢) (j + (i.succ.val : ℤ) - 1)) Δ₀
    (X.weightFlag h j hb ht) (X.srcFamily h j hb ht) (X.weight_target h j hb ht)

#print axioms windowArrows
#print axioms windowArrows_glue
end Positive.Active.SelectedFrame.SectionModel
end
