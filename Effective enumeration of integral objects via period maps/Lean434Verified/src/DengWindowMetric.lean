import DengMarkedPlateau
import DengWindowContract
import DengGradeMetric
import DengWindowProjection

/-! # Common marked coordinates at every position of the weight window

On the open sheet use the actual quotient metric, pulled back through the
canonical projection (also at the highest filtration step). The bottom
case uses vanishing of the true predecessor grade; the successor cases
use the actual active logarithmic differential.
-/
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
attribute [local irreducible] Restriction.generalChart Restriction.generalSystem
set_option maxHeartbeats 1050000
open SatSingular SatSingular.GramImage SatSingular.GramTransition
local notation "𝒞" => X.r.generalChart h X.T.B
local notation "ρ₀" => X.weightSource h j hb ht
local notation "g₀" => X.r.generalGradeGram h X.T.B

/-- Pullback of the actual metric on the successive quotient, for the
same projection as in the definition of `windowActive`. -/
def windowGram (i : Fin (l+2)) (z : Off Δ₁) (v w : (T₀).block i z.val) : ℂ :=
  (g₀) (j + (i.val : ℤ)) z.property ((ρ₀) i z.val v) ((ρ₀) i z.val w)

theorem windowMetric_succ (hx : x.val.support ∉ (Set.range X.T.B.w.hom)ᶜ) (i : Fin (l+1)) :
    WindowMarked (Y := Z₁) (D := D₁) (E := Δ₁) (M₀) (T₀) ⟨x,hx⟩ (j + (i.succ.val : ℤ))
      (θ₀) i.succ (X.windowGram h j hb ht i.succ) := by
  refine X.windowPair_induction h j hb ht (fun L ↦
    WindowMarked (Y := Z₁) (D := D₁) (E := Δ₁) (M₀) (T₀) ⟨x,hx⟩ (j + (i.succ.val : ℤ))
      (ActiveLift.smallArrows (T := T₀) (θ := L.full) X.windowSubset L.lifts)
        i.succ (X.windowGram h j hb ht i.succ)) ?_
  have hc := X.r.gradeMetric_at h X.T.B (j + (i.succ.val : ℤ)) (X.weight_upper h j hb ht i.succ)
    (X.weight_bound h j hb i.succ) (X.weight_lower h j hb i) (x := x) hx
  have lift := WindowMarked.successor (Y := Z₁) (l := l) (D := D₁) (E := Δ₁) (V := Cn k₀)
    (U := X.r.V) (M₀) (T₀) ⟨x,hx⟩ (j + (i.succ.val : ℤ)) X.windowSubset
    (fun i ↦ (𝒢) (j + (i.succ.val : ℤ))) (fun i ↦ (𝒢) (j + (i.succ.val : ℤ) - 1))
    (X.srcFamily h j hb ht) (X.weight_target h j hb ht)
    (X.windowGradeArrows h j hb ht) (X.windowGradeLifts h j hb ht)
    i (X.srcFamily_onto h j hb ht i x) (fun z ↦ (g₀) (j + (i.succ.val : ℤ)) z.property)
  have result := lift hc
  exact result


theorem windowMetric_zero (hx : x.val.support ∉ (Set.range X.T.B.w.hom)ᶜ) (hj : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀) :
    WindowMarked (Y := Z₁) (D := D₁) (E := Δ₁) (M₀) (T₀) ⟨x,hx⟩ (j + ((0 : Fin (l+2)).val : ℤ))
      (θ₀) 0 (X.windowGram h j hb ht 0) := by
  let p := j + ((0 : Fin (l+2)).val : ℤ)
  have hp (y : (Z₁).ratPt) : (𝒞 y).m.rankAtCenter p = k₀ := by
    simpa only [p, Fin.val_zero, Nat.cast_zero, add_zero] using X.weight_bottom_rank h j hb hj y
  have he (y : (Z₁).ratPt) : (𝒞 y).m.rankAtCenter (p-1) = (𝒞 y).m.rankAtCenter p :=
    (𝒞 y).rankAtCenter_pred_of_full (hp y)
  have hz := X.r.generalGrade_freeAt_plateau h X.T.B (p-1) x (by rw [sub_add_cancel]; exact he x)
  have hd : ∀ y, (𝒞 y).RankBound (p-1) := by
    intro y
    refine (𝒞 y).rankBound_of_proper _ fun _ hlt ↦ ?_
    exact ((he y).trans (hp y)).not_lt hlt |>.elim
  have hc := X.r.gradeMetric_at h X.T.B p (X.weight_upper h j hb ht 0)
    (X.weight_bound h j hb 0) hd (x := x) hx
  exact WindowMarked.bottom_of_zero_grade (Y := Z₁) (l := l) (D := D₁) (E := Δ₁) (V := Cn k₀)
    (U := X.r.V) (K := K₀) (P := (𝒢) p) (B := (𝒢) (p-1))
    (M₀) (T₀) ⟨x,hx⟩ p (fun z ↦ (g₀) p z.property) (θ₀) ((ρ₀) 0)
    (X.weightSource_onto h j hb ht 0 x) hz hc

/-- Uniform in the position, including the terminal position of an iterate. -/
theorem windowMetric_at (hx : x.val.support ∉ (Set.range X.T.B.w.hom)ᶜ) (hj : ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀) (i : Fin (l+2)) :
    WindowMarked (Y := Z₁) (D := D₁) (E := Δ₁) (M₀) (T₀) ⟨x,hx⟩ (j + (i.val : ℤ))
      (θ₀) i (X.windowGram h j hb ht i) := by
  cases i using Fin.cases with
  | zero => exact X.windowMetric_zero h j hb ht hx hj
  | succ i => exact X.windowMetric_succ h j hb ht hx i

#print axioms windowGram
#print axioms windowMetric_succ
#print axioms windowMetric_zero
#print axioms windowMetric_at
end Positive.Active.SelectedFrame.SectionModel
end
