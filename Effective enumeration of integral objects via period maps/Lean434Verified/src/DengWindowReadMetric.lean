import DengWindowMetric
import DengProjectedWeight
import DengWindowRead
import DengGramMarked
import DengSatCollars

/-! # Intrinsic inverse determinant on an actual weight window

The pairing is the Hilbert quotient metric even at the last position of
an iterate. The algebraic submodule, the matched differential and the
projection read by the metric are unchanged throughout. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard OAI.NumberTheory.Vojta.Geometry
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 650000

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
include ht in
/-- A nonpositive index is sufficient, but not necessary. The top witness
already supplies the point, so this special case needs no extra data. -/
theorem window_bottom_of_nonpos (hj : j ≤ 0) :
    ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀ := by
  obtain ⟨y, _⟩ := ht
  exact ⟨y, (𝒞 y).rankAtCenter_of_nonpos hj⟩

/-- The projection in the numerical test and the Hermitian pairing in the
marked differential are computed by the same quotient map. -/
theorem windowRead_gram (i : Fin (l+2)) :
    (fun (z : Off Δ₁) (v w : (T₀).block i z.val) ↦
      inner ℂ ((ℛ) i z v) ((ℛ) i z w)) = X.windowGram h j hb ht i := by
  delta windowGram windowRead Restriction.generalGradeGram projectedRead readAlong
  delta Restriction.generalFlag Restriction.generalWeightBundle GramPolar.gradeGram GramPolar.gradeRead
  rfl

theorem windowRead_marked (i : Fin (l+2))
    (hj : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀) (z : Off Δ₁) :
    MarkedAt (Y := Z₁) (P := (T₀).block i) (B := (T₀).block (prev i)) (K := K₀)
      (M₀) z (j + (i.val : ℤ)) (outgoing (T₀).block (fun r ↦ ((θ₀) r).glue) i)
      (fun y v w ↦ inner ℂ ((ℛ) i y v) ((ℛ) i y w)) := by
  rw [X.windowRead_gram h j hb ht i]
  have hm := X.windowMetric_at h j hb ht (x := z.val) z.property hj i
  unfold WindowMarked at hm
  exact hm

#print axioms windowRead_gram
#print axioms windowRead_marked

#print axioms window_bottom_of_nonpos
end Positive.Active.SelectedFrame.SectionModel
end
