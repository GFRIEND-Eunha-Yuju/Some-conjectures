import DengGradeAuto
import DengSupportExact

/-! # Moving an already marked window to the occupied endpoint

The numerical search and reflection in the effective Tate grading give the
same endpoint. Moving along the top plateau preserves the analytic line,
including its lower metric estimate. If the window is long enough, both
initial submodules are the entire extended bundle. -/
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
variable (j : ℤ) (ht : X.WeightTop h j)

/-- The top obtained by reflection agrees with the finite maximum, even if
there is no jump at the nominal endpoint of the original window. -/
theorem profile_eq_occupied : u₀ = X.weightLast h x₁ j ht := by
  let q := X.weightLast h x₁ j ht
  have ht' := (X.weight_sharp_window_iff h x₁ j ht).1
  have hz : (𝒫) (q - N₁ + N₁ + 1) = ⊥ := by
    rw [sub_add_cancel, X.profile_flag_bot_iff h x₁]
    exact (X.weightLast_ranks h x₁ j ht x₁).2
  have hh := ((X.profile_strict_iff h x₁ (q - N₁)).mp ⟨ht',hz⟩).1
  exact (sub_left_inj.mp hh).symm

include ht in
theorem normalized_top : X.WeightTop h s₀ :=
  ((X.profile_strict_iff h x₁ s₀).mpr ⟨rfl,(X.profile_top_iff h x₁).mp ⟨j,ht⟩⟩).1

include ht in
/-- Exact width; reaching weight zero is not necessary. -/
theorem normalized_bottom_iff :
    (∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter s₀ = k₀) ↔
      2 * (u₀ - width I) ≤ N₁ := by
  unfold profileStart
  rw [X.profile_eq_occupied h x₁ j ht]
  exact (X.weight_sharp_window_iff h x₁ j ht).2

variable (hb : X.WeightBounds h j)
local notation "t₀" => X.normalized_top h x₁ j ht
local notation "T₁" => X.weightFlag h j hb ht
local notation "T₂" => X.weightFlag h s₀ b₀ t₀


private theorem flag_step_eq (i : Fin (l+2)) :
    (T₁).step i = ((𝒫) (j + (i.val : ℤ))).mod := rfl

private theorem flag_bottom_eq : (T₁).step 0 = ((𝒫) j).mod := by
  rw [X.flag_step_eq h j ht hb, Fin.val_zero, Nat.cast_zero, add_zero]

/-- Moving the endpoint does not change the top as a holomorphic line. -/
theorem normalized_top_isomorphic : (T₁).top.Isomorphic (T₂).top := by
  have he := (X.profile_flag_eq_iff h x₁ (j + (Fin.val (last₀) : ℤ)) (s₀ + (Fin.val (last₀) : ℤ))).mpr
    ((X.weight_top_rank h j hb ht x₁).trans (X.weight_top_rank h s₀ b₀ t₀ x₁).symm)
  have e : (T₁).step last₀ = (T₂).step last₀ := by
    rw [X.flag_step_eq h j ht hb, X.flag_step_eq h s₀ t₀ b₀, he]
  apply LineBundle.isomorphic_iff_equiv.mpr
  have w : (T₁).top.toMod.Equiv ((T₂).step last₀) := e ▸ (T₁).identify
  exact ⟨w.trans (T₂).identify.symm⟩

theorem normalized_marking {L' : HolLine (Off D₁)} {w : Off D₁ → ℝ}
    (hm : LowerFrames D₁ L' w (T₁).top) : LowerFrames D₁ L' w (T₂).top :=
  hm.change (X.normalized_top_isomorphic h x₁ j ht hb)

/-- In the sharp range the bottom two subobjects actually agree. Thus the
algebraization of the ambient module need not be given a second time. -/
theorem normalized_ambient (ha : (T₁).Ambient) (hlen : 2 * (u₀ - width I) ≤ N₁) :
    (T₂).Ambient := by
  obtain ⟨y,hy⟩ := (X.normalized_bottom_iff h x₁ j ht).mpr hlen
  have hs : (𝒫) s₀ = ⊤ := (X.profile_flag_top_iff h y s₀).mpr hy
  have hj : j ≤ s₀ := by
    unfold profileStart
    rw [X.profile_eq_occupied h x₁ j ht]
    exact le_sub_iff_add_le.mpr (X.weightLast_spec h x₁ j ht).1
  have he : (𝒫) j = (𝒫) s₀ := le_antisymm (by rw [hs]; exact le_top)
    (X.r.generalFlag_antitone h X.T.B hj)
  have he' : (T₁).step 0 = (T₂).step 0 := by
    rw [X.flag_bottom_eq h j ht hb, X.flag_bottom_eq h s₀ t₀ b₀, he]
  unfold AnalyticFlag.Ambient at ha ⊢
  rwa [← he']

#print axioms profile_eq_occupied
#print axioms normalized_top
#print axioms normalized_bottom_iff
#print axioms normalized_top_isomorphic
#print axioms normalized_marking
#print axioms normalized_ambient
end Positive.Active.SelectedFrame.SectionModel
end
