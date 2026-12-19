import DengWindowReadMetric
import DengProjectedExtra

noncomputable section
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard OAI.NumberTheory.Vojta.Geometry
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 1800000

open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open CategoryTheory.Limits Bridge434.Cech Bridge434.Jac OAI.NumberTheory.EffectiveVojta
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames
open scoped TensorProduct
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
attribute [local irreducible] Restriction.generalChart Restriction.generalSystem
open SatSingular SatSingular.GramImage SatSingular.GramTransition
local notation "𝒞" => X.r.generalChart h X.T.B
local notation "ρ₀" => X.weightSource h j hb ht
local notation "g₀" => X.r.generalGradeGram h X.T.B
open OAI.NumberTheory.Vojta.Geometry.Volume OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open TorsionDet KernelSym SatPositive Kahler SatSingular.GramBound
local notation "𝒜" => X.r.generalSystem h X.T.B
local notation "𝒫" => X.r.generalFlag h X.T.B
local notation "ι₀" => X.r.generalFlag_succ h X.T.B

local notation "ℛ" => X.windowRead h j hb ht

open Higgs.Plucker
/-- The actual window projection is slowly growing on regular sections,
including when the source is the last step of the filtration. -/
theorem windowRead_slow (i : Fin (l+2)) (y : (Z₁).ratPt) (a : Equation Δ₁ y)
    (v : ((T₀).block i).Raw) (hv : ((T₀).block i).RegAt y v) :
    Slow (punct Δ₁ y) (fun p ↦ a.radius p.val) (fun p ↦ ‖(ℛ) i p (v p.val)‖) := by
  exact readAlong_slow (𝒜) ((𝒫) (j + (i.val : ℤ))).subtype
    (GradedFrame.project ((ι₀) (j + (i.val : ℤ))))
    (ModSh.Sub.inclusion ((ι₀) (j + (i.val : ℤ)))).range.mkQ_surjective ((ρ₀) i) hv a

#print axioms windowRead_slow
end Positive.Active.SelectedFrame.SectionModel
end
