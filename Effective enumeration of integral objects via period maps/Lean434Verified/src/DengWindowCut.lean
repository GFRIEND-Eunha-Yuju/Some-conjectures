import DengWindowWeightMetric
import DengWindowSaturation

/-! # Canonical cut from the projected terminal image

Use the saturation in the last kernel, its composite inclusion in the actual
piece, and only the inverse determinant restricted to the boundary strata.
The numerical hypothesis below is on the entire complement of the boundary.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 650000
open CategoryTheory.Limits Bridge434.Cech Bridge434.Jac OAI.NumberTheory.EffectiveVojta
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames
namespace Positive.Active.SelectedFrame.SectionModel.MarkedGrading
open Deng Higgs PathGeneration.LocalSystem OrderComparison Restriction Deng.TorsionDet
  Deng.MetricCocycle Deng.SatSingular
open scoped TensorProduct
attribute [local instance] discreteGL discreteGL_spec SheetModel.integral SheetModel.smooth SheetModel.proj
  WindowCompletion.inc FinitePatch.et FinitePatch.inc FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {I : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag I)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag I) x}
  {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
  {F : SelectedFrame G H L f P} {l : ℕ} {X : F.SectionModel (l+1)}
  {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] E} {h : PureFrameGrading.Compatible b G F.A F.q} {n : ℕ}
  (A : X.MarkedGrading h n) (hu : UpperPower h X.W n X.D)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {M : Model V}
local notation "hQ" => vb_of_split A.vb A.e
local notation "C₁" => gradingOfBlocks A.Q hQ A.θ
local notation "hL" => le_of_eq (And.left (gradingOfBlocks_spec A.Q hQ A.θ))
local notation "hB" => gradingOfBlocks_last_vb A.Q hQ A.θ
local notation "i₁" => A.initial hu
local notation "hi₁" => A.nonzero hu
local notation "R₁" => X.T.lastRank C₁ i₁ hi₁ hL hB
local notation "k₁" => Chain.lastOrder (Chain.ofGrading C₁) i₁ hi₁
local notation "θ₁" => Chain.θ (Chain.ofGrading C₁) k₁
local notation "j₁" => X.T.lastInclusion C₁ i₁ hi₁ hL hB
local notation "S₁" => saturation (ModSh.Hom.comp (ModSh.Sub.subtype (ModSh.Hom.ker θ₁)) j₁)
local notation "N₁" => Chain.piece (Chain.ofGrading C₁) k₁
local notation "K₁" => X.T.lastSaturation C₁ i₁ hi₁ hL hB
local notation "ι₁" => ModSh.Hom.comp (ModSh.Sub.subtype (ModSh.Hom.ker θ₁))
  (ModSh.Sub.subtype K₁)
open Deng.AlgebraicBlocks Deng.BlockRead Deng.SatSingular.GramImage
local notation "Z₁" => X.T.B.Z
local notation "Δ" => (Set.range X.T.B.w.hom)ᶜ
local notation "𝒞" => X.r.generalChart h X.T.B
local notation "k₀" => finrank ℂ (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀)
local notation "hK" => ModSh.FP.ft (X.T.lastSaturation_fp C₁ i₁ hi₁ hL hB)
local notation "hrK" => X.T.lastSaturation_rank C₁ i₁ hi₁ hL hB
local notation "hN" => SatKernel.graded_piece_vb_all C₁ hB k₁
local notation "D₁" => X.T.lastSatDet C₁ i₁ hi₁ hL hB
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable (j : ℤ) (hb : X.WeightBounds h j) (ht : X.WeightTop h j)
local notation "T₀" => X.weightFlag h j hb ht
local notation "d₀" => X.windowActive h j hb ht
variable (ha : (X.weightFlag h j hb ht).Ambient)
  (c : X.BlockComparison h ((X.weightFlag h j hb ht).grading ha (X.windowActive h j hb ht)) A)

open Deng.KernelSym Deng.SatPositive Kahler
local notation "W₁" => A.windowMatch hu j hb ht ha c
local notation "e₁" => ModSh.Hom.comp (ModSh.Sub.subtype (ModSh.Hom.ker θ₁)) j₁

/-- No chosen frames or comparisons of Hermitian forms occur in the test. -/
theorem cut_of_window_rank
    (hj : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀)
    (hi : X.WindowRank h j hb ht (W₁).index (W₁).u S₁ R₁)
    (hp : ∀ K : Set (Z₁).X, IsClosed K → IsIrreducible K → K ⊆ Δ → K.Infinite →
      Approximable ((boundaryIdeal K).subschemeι.lineMap (D₁)⁻¹)) :
    CanonicalCut X.T.B.Z (pullLine X.j) := by
  obtain ⟨T,hg⟩ := X.window_generated h j hb ht (W₁) (ι₁) (S₁) (hK) (hrK) (hN) hj
    (X.T.lastSaturation_ambient C₁ i₁ hi₁ hL hB) (X.T.lastSaturation_le_ker C₁ i₁ hi₁ hL hB)
    hi hp
  exact A.cut_of_generated_sat hu (T := T) hg

/-- It suffices to check the original image, before saturation. -/
theorem cut_of_window_image
    (hj : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀)
    (hi : X.WindowRank h j hb ht (W₁).index (W₁).u (e₁).range R₁)
    (hp : ∀ K : Set (Z₁).X, IsClosed K → IsIrreducible K → K ⊆ Δ → K.Infinite →
      Approximable ((boundaryIdeal K).subschemeι.lineMap (D₁)⁻¹)) :
    CanonicalCut X.T.B.Z (pullLine X.j) :=
  A.cut_of_window_rank hu j hb ht ha c hj
    (WindowRank.saturation X h j hb ht (W₁).index (W₁).u (e₁) hi) hp

/-- When the complement is finite, the boundary condition is empty. -/
theorem cut_of_window_rank_finite
    (hj : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀)
    (hi : X.WindowRank h j hb ht (W₁).index (W₁).u S₁ R₁) (hf : (Δ).Finite) :
    CanonicalCut X.T.B.Z (pullLine X.j) :=
  A.cut_of_window_rank hu j hb ht ha c hj hi
    (fun _ _ _ hsub hinf ↦ (hinf (hf.subset hsub)).elim)

#print axioms cut_of_window_rank
#print axioms cut_of_window_image
#print axioms cut_of_window_rank_finite
end Positive.Active.SelectedFrame.SectionModel.MarkedGrading
end
