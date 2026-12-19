import DengWindowNormalize
import DengWindowOpenCut
import WholeCurveWindow

/-! # From the marked analytic flag on a curve to the actual finite quotient

The algebraic blocks, their comparison, the index of the last image, the
projected rank, the exceptional set and the determinant estimates are not
inputs.  The lower marking on the original top line is still required. -/
noncomputable section
open Module AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open Bridge434.Cech Bridge434.Jac OAI.NumberTheory.EffectiveVojta
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Hodge.HodgeGrading Q478.Twelve.PeriodFrames Q478.Twelve.PolarizedFrames
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 650000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true

namespace Positive.Active.SelectedFrame.SectionModel
open Deng Higgs PathGeneration.LocalSystem OrderComparison Deng.AlgebraicBlocks
  Deng.BlockRead PureFrameTate WindowWeights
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
local notation "Z₁" => X.T.B.Z
local notation "D₁" => X.T.B.boundary.divisor
local notation "K₁" => logCotangent X.T.B.Z.π D₁
local notation "𝒞" => X.r.generalChart h X.T.B
local notation "N₀" => Commutant (J := J) G H F.A F.q F.i₀
local notation "k₀" => finrank ℂ (ℂ ⊗[ℝ] N₀)
variable (x₁ : X.T.B.Z.ratPt)
local notation "z₀" => X.r.representative (Restriction.BoxMarking.u (Restriction.GeneralChart.m (𝒞 x₁)))
local notation "Aₓ" => effective F.C h z₀
local notation "N₁" => ((l+1 : ℕ) : ℤ)
local notation "𝒫" => X.r.generalFlag h X.T.B
local notation "u₀" => X.profileHeight h x₁
local notation "s₀" => X.profileStart h x₁
local notation "b₀" => X.weightBounds_arbitrary h (s₀)
local notation "last₀" => Fin.last (l+1)
open Restriction Deng.MetricCocycle Whole.HypothesisCut
attribute [local irreducible] generalChart generalSystem
variable {n : ℕ} (hu : UpperPower h X.W n X.D)
local notation "g₀" => X.r.griffithsLine h X.T.B ^ n
local notation "w₀" => X.r.resolvedWeight h X.W X.T.B ^ n

include hu in
/-- Only a marking, generation and the two endpoint tests are used here.
The active arrows are descended, rather than supplied by an arbitrary grading. -/
theorem cut_of_marked_curve (j : ℤ) (ht : X.WeightTop h j)
    (ha : (X.weightFlag h j (X.weightBounds_arbitrary h j) ht).Ambient)
    (hm : LowerFrames D₁ g₀ w₀ (X.weightFlag h j (X.weightBounds_arbitrary h j) ht).top)
    (hj : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀)
    (hz : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter (j + (Fin.val last₀ : ℤ) + 1) = 0)
    (hd : topologicalKrullDim P.O.X = 1) : CanonicalCut X.T.B.Z (pullLine X.j) := by
  let hb := X.weightBounds_arbitrary h j
  obtain ⟨A,c⟩ := X.weightBlocks h j hb ht ha (X.windowActive h j hb ht) hm
  exact A.cut_of_window_curve hu j hb ht ha c hj (fun _ ↦ hz) (X.curve_geometry hd).1.le

include hu in
/-- The marking can be given on any plateau of multiplicity one. The
width is measured using the support, not the artificial Tate origin. -/
theorem cut_of_normalized_curve (j : ℤ) (ht : X.WeightTop h j)
    (ha : (X.weightFlag h j (X.weightBounds_arbitrary h j) ht).Ambient)
    (hm : LowerFrames D₁ g₀ w₀ (X.weightFlag h j (X.weightBounds_arbitrary h j) ht).top)
    (hlen : 2 * (u₀ - width I) ≤ N₁) (hd : topologicalKrullDim P.O.X = 1) :
    CanonicalCut X.T.B.Z (pullLine X.j) := by
  let hb := X.weightBounds_arbitrary h j
  exact X.cut_of_marked_curve h hu s₀ (X.normalized_top h x₁ j ht)
    (X.normalized_ambient h x₁ j ht hb ha hlen) (X.normalized_marking h x₁ j ht hb hm)
    ((X.normalized_bottom_iff h x₁ j ht).mpr hlen) (X.profile_above_last h x₁) hd

include hu in
/-- A sufficient numerical version for simple jumps: no algebraization,
rank-one, terminal comparison, or metric positivity assumption on strata.
This does not assert that the jumps of a general variation are simple. -/
theorem target_of_simple_curve [Nontrivial H]
    (hs : ∀ q : ℤ, s₀ ≤ q → 0 ≤ q → q ≤ u₀ →
      (𝒞 x₁).m.rankAtCenter q - (𝒞 x₁).m.rankAtCenter (q+1) ≤ 1)
    (hm : LowerFrames D₁ g₀ w₀ (X.weightFlag h s₀ b₀ (X.profile_top h x₁ hs)).top)
    (hlen : 2 * (u₀ - width I) ≤ N₁) (hd : topologicalKrullDim P.O.X = 1) :
    OpenTarget X.T.A := by
  have hc := X.cut_of_marked_curve h hu s₀ (X.profile_top h x₁ hs) (X.profile_ambient h x₁ hs) hm
    ((X.normalized_bottom_iff h x₁ s₀ (X.profile_top h x₁ hs)).mpr hlen)
    (X.profile_above_last h x₁) hd
  have := X.T.B.op
  have : IsDominant X.T.B.w.hom := ⟨X.T.B.dense⟩
  exact OpenTarget.of_pair (X := X.T.A) (Y := Z₁)
    (zero_lt_one.trans_eq (X.curve_geometry hd).1.symm) ((X.T.hyperplane_iff X.j).mp hc)
    X.T.B.v.hom X.T.B.w.hom (X.T.B.w.over.trans X.T.B.v.over.symm)

#print axioms cut_of_marked_curve
#print axioms cut_of_normalized_curve
#print axioms target_of_simple_curve
end Positive.Active.SelectedFrame.SectionModel
end
