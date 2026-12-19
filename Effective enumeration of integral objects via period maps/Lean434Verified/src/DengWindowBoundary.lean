import DengFactorArrow
import DengActiveMono

/-! # Restriction of the logarithmic target of the weight differential

The small divisor consists of the meridians selected on this actual sheet.
There is no assumption that it is the entire complement.  On every stalk the
coefficient module is free because it is a nonfinal filtration quotient. -/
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
open BlockRead Q478.Cover Q478.Cover.BoundaryInertia TransverseOrders BoundaryDetection
  HodgeAdapter LogPullback Resolved
local notation "Δ₁" => (Set.range X.T.B.w.hom)ᶜ

theorem windowSubset : D₁ ⊆ Δ₁ := by
  rw [← complement_of_square X.T.B.square]
  exact X.T.B.boundary.subset

theorem windowSNC : SNC X.T.B.Z.π Δ₁ := by
  rw [← complement_of_square X.T.B.square]
  exact X.T.B.full_snc

/- Keep the inclusion arguments opaque to elaboration when taking stalks of
large quotient sheaves. Both source and target are the actual log tensors. -/
namespace BoundaryMap
variable {Z : SchFT ℂ} {D E : Set Z.X} (s : D ⊆ E) (B : ModSh.{0,0,0} (HolSheaf Z.ratPt))

def StalkMono : Prop := ∀ x : Z.ratPt, Function.Injective (activeTensor s B x)
def OffEpi : Prop := ∀ x : Z.ratPt, x.val.support ∉ E → Function.Surjective (activeTensor s B x)
def GermEpi : Prop := ∀ x : Z.ratPt, D =ᶠ[𝓝 x.val.support] E → Function.Surjective (activeTensor s B x)

theorem mono (hD : SNC Z.π D) (hE : SNC Z.π E) (hv : B.VB) : StalkMono s B :=
  activeTensor_injective s hD hE B hv

theorem off (hD : SNC Z.π D) (hE : SNC Z.π E) : OffEpi s B :=
  activeTensor_surjective s hD hE B

theorem same (hD : SNC Z.π D) (hE : SNC Z.π E) : GermEpi s B :=
  activeTensor_surjective_of_eventuallyEq s hD hE B
end BoundaryMap

include hb ht in
theorem windowInclusion_injective (i : ℓ) :
    BoundaryMap.StalkMono X.windowSubset ((𝒢) (j + (i.succ.val : ℤ) - 1)) := by
  apply BoundaryMap.mono _ _ X.T.B.active_snc X.windowSNC
  rw [← X.weight_target h j hb ht i]
  exact (T₀).block_vb i

theorem windowInclusion_surjective (i : ℓ) :
    BoundaryMap.OffEpi X.windowSubset ((𝒢) (j + (i.succ.val : ℤ) - 1)) :=
  BoundaryMap.off _ _ X.T.B.active_snc X.windowSNC

theorem windowInclusion_surjective_of_germ (i : ℓ) :
    BoundaryMap.GermEpi X.windowSubset ((𝒢) (j + (i.succ.val : ℤ) - 1)) :=
  BoundaryMap.same _ _ X.T.B.active_snc X.windowSNC

#print axioms windowSubset
#print axioms windowSNC
#print axioms windowInclusion_injective
#print axioms windowInclusion_surjective
#print axioms windowInclusion_surjective_of_germ
end Positive.Active.SelectedFrame.SectionModel
end
