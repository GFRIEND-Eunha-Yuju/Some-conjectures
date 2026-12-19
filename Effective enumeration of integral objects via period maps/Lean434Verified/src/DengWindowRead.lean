import DengWindowSaturation
import DengWindowProjection
import DengGramMarked
import DengSatCollars

/-! # The rank test for projected algebraic columns

The full last step maps onto the adjacent quotient. The same test
applies to all window positions, including that last one. -/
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
namespace Positive.Active.Deng.SatSingular.GramBound
open GramTransition GramImage TorsionDet BlockRead GradedFrame
open Higgs.Plucker.GeneralSNC.Descent
open Module
variable {Z : SchFT ℂ} [IsIntegral Z.X] {D : Set Z.X} {k : ℕ} (R : System D k)
  {P Q : R.bundle.Sub} (a : P ≤ Q) {C : ModSh.{0,0,0} (HolSheaf Z.ratPt)}
  (s : C.Hom (subquotient a)) {N B : ModSh.{0,0,0} Z.X.𝒪}
  (u : ModSh.Map (Z.π.anHolMap cxPt) N C)

/-- First read the adjacent quotient, then precompose with the actual
source projection. In particular the source need not be a quotient. -/
abbrev projectedRead := readAlong R Q.subtype (GradedFrame.project a)
  (ModSh.Sub.inclusion a).range.mkQ_surjective s

/-- Test the linear span over the residue field *after* projection. -/
def ProjectedRank (A : N.Sub) (r : ℕ) : Prop :=
  ∀ z : Off D, r ≤ finrank ℂ (fibreSpan u (projectedRead R a s) A z)

theorem ProjectedRank.saturate (e : B.Hom N) {r : ℕ} (hi : ProjectedRank R a s u e.range r) :
    ProjectedRank R a s u (saturation e) r :=
  fun z ↦ rank_bound_saturated e u (projectedRead R a s) z (hi z)

#print axioms ProjectedRank.saturate
end Positive.Active.Deng.SatSingular.GramBound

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
variable {x : X.T.B.Z.ratPt} (hx : x.val.support ∉ Δ₁)
open SatSingular SatSingular.GramImage SatSingular.GramTransition
local notation "𝒞" => X.r.generalChart h X.T.B
local notation "ρ₀" => X.weightSource h j hb ht
open OAI.NumberTheory.Vojta.Geometry.Volume OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open TorsionDet KernelSym SatPositive Kahler SatSingular.GramBound
local notation "𝒜" => X.r.generalSystem h X.T.B
local notation "𝒮" => X.r.generalFibreStep h X.T.B
local notation "ι₀" => X.r.generalFlag_succ h X.T.B

local notation "𝒫" => X.r.generalFlag h X.T.B

/-- The source is not replaced by a quotient at the top of the window. -/
abbrev windowRead (i : Fin (l+2)) :=
  projectedRead (𝒜) (P := (𝒫) (j + (i.val : ℤ) + 1)) (Q := (𝒫) (j + (i.val : ℤ)))
    ((ι₀) (j + (i.val : ℤ))) ((ρ₀) i)

variable {N B : ModSh.{0,0,0} X.T.B.Z.X.𝒪} {r : ℕ}

/-- This is a numerical rank test on every point of the complement,
not only at a generic point or on an unspecified dense open. -/
@[reducible] def WindowRank (i : Fin (l+2))
    (u : ModSh.Map (X.T.B.Z.π.anHolMap cxPt) N ((X.weightFlag h j hb ht).block i))
    (A : N.Sub) (r : ℕ) : Prop :=
  ProjectedRank (𝒜) (P := (𝒫) (j + (i.val : ℤ) + 1)) (Q := (𝒫) (j + (i.val : ℤ)))
    (C := (X.weightFlag h j hb ht).block i) (N := N)
    ((ι₀) (j + (i.val : ℤ))) ((ρ₀) i) u A r

theorem WindowRank.saturation (i : Fin (l+2))
    (u : ModSh.Map (X.T.B.Z.π.anHolMap cxPt) N ((X.weightFlag h j hb ht).block i))
    (e : B.Hom N) (hi : X.WindowRank h j hb ht i u e.range r) :
    X.WindowRank h j hb ht i u (TorsionDet.saturation e) r :=
  ProjectedRank.saturate (𝒜) (P := (𝒫) (j + (i.val : ℤ) + 1)) (Q := (𝒫) (j + (i.val : ℤ)))
    (C := (X.weightFlag h j hb ht).block i) (N := N) (B := B)
    ((ι₀) (j + (i.val : ℤ))) ((ρ₀) i) u e hi

#print axioms windowRead
#print axioms WindowRank
#print axioms WindowRank.saturation
end Positive.Active.SelectedFrame.SectionModel
end
