import DengGradeTop

/-! # The final line and the genuine sources of the weight arrows

The upper bound immediately beyond the finite window is forced by the rank
of its last step. The projection at that step is not replaced by an identity.
-/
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

include hb ht in
theorem weight_top_rank (x : (Z₁).ratPt) :
    (𝒞 x).m.rankAtCenter (j + ((Fin.last (l+1)).val : ℤ)) = 1 := by
  have := ret_ratPt_connected (Z₁)
  obtain ⟨y,hy⟩ := ht
  have hc := rank_locally_constant (X.weight_free h j hb (Fin.last _))
  exact (hc.apply_eq_of_preconnectedSpace x y).trans hy

include hb ht in
theorem weight_upper (i : Fin (l+2)) (x : (Z₁).ratPt) :
    (𝒞 x).RankBound (j + (i.val : ℤ) + 1) := by
  cases i using Fin.lastCases with
  | last =>
    exact (𝒞 x).rankBound_above_line (X.weight_top_rank h j hb ht x).le
      (X.weight_bound h j hb (Fin.last _) x) (by omega)
  | cast i =>
    have hu := X.weight_bound h j hb i.succ x
    rw [Fin.val_succ,Nat.cast_succ,← add_assoc] at hu
    exact hu

include hb in
theorem weight_lower (i : Fin (l+1)) (x : (Z₁).ratPt) :
    (𝒞 x).RankBound (j + (i.succ.val : ℤ) - 1) := by
  rw [Fin.val_succ,Nat.cast_succ,← add_assoc,add_sub_cancel_right]
  exact X.weight_bound h j hb i.castSucc x

namespace WindowSource
variable {Z : SchFT ℂ} {m : ℕ} {B : ModSh.{0,0,0} (HolSheaf Z.ratPt)}
    (P : ℤ → B.Sub) (q : ∀ p, P (p+1) ≤ P p) (t : ℤ)
    (a : ∀ i : Fin (m+1), P (t + (i.succ.val : ℤ)) ≤ P (t + (i.castSucc.val : ℤ)))
    (N : AnalyticFlag.Nested (fun i : Fin (m+2) ↦ P (t + (i.val : ℤ))) a)

/-- Use the last projection rather than treating the last filtration step as an adjacent grade. -/
def data (e : ∀ i : Fin (m+1), N.flag.block i.castSucc = GradedFrame.subquotient (q (t + (i.val : ℤ))))
    (i : Fin (m+2)) : { f : (N.flag.block i).Hom (GradedFrame.subquotient (q (t + (i.val : ℤ)))) //
      ∀ x, Function.Surjective (f x) } := by
  cases i using Fin.lastCases with
  | last =>
    rw [AnalyticFlag.block_last]
    exact ⟨GradedFrame.project (q _), (ModSh.Sub.inclusion (q _)).range.mkQ_surjective⟩
  | cast i =>
    rw [e i]
    exact ⟨ModSh.Hom.id _,fun _ y ↦ ⟨y,rfl⟩⟩
end WindowSource
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1000000

def weightSourceData := WindowSource.data (Z := Z₁) (m := l) (B := X.r.generalWeightBundle h X.T.B)
    (X.r.generalFlag h X.T.B) (X.r.generalFlag_succ h X.T.B) j (X.weight_le h j)
    (X.weightData h j hb ht) (X.weight_block h j hb ht)

def weightSource (i : Fin (l+2)) : ((T₀).block i).Hom ((𝒢) (j + (i.val : ℤ))) :=
  (X.weightSourceData h j hb ht i).val

theorem weightSource_onto (i : Fin (l+2)) (x : (Z₁).ratPt) :
    Function.Surjective (X.weightSource h j hb ht i x) :=
  (X.weightSourceData h j hb ht i).property x

#print axioms weightSource_onto
theorem weight_target (i : Fin (l+1)) :
    (T₀).block i.castSucc = (𝒢) (j + (i.succ.val : ℤ) - 1) := by
  rw [Fin.val_succ,Nat.cast_succ,← add_assoc,add_sub_cancel_right]
  exact X.weight_block h j hb ht i

#print axioms weight_top_rank
#print axioms weight_upper
#print axioms weight_lower
#print axioms weightSource
#print axioms weight_target
end Positive.Active.SelectedFrame.SectionModel
end
