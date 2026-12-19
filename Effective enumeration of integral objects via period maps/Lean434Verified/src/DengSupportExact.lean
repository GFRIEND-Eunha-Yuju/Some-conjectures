import DengSupportBottom

/-! # Exact bottom and length of the chosen weight window (§4.3)

A one-dimensional tail can start strictly before its last occupied weight.
Its excess `q - (j + N)` counts toward the height covered by a window of
`N` arrows. No boundary estimate is needed for the numerical criteria.
-/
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

/-- The last occupied weight at one centre detects *every* full step at any
centre. This also applies when the top multiplicity is not one. -/
theorem weight_full_iff_of_last {q : ℤ}
    (hq : IsGreatest {i : ℤ | (Aₓ).piece i ≠ ⊥} q) (p : ℤ) (y : (Z₁).ratPt) :
    (𝒞 y).m.rankAtCenter p = k₀ ↔ p ≤ 2 * width I - q := by
  rw [X.weight_center_rank h p y x₁, ← X.weight_support_iff_full h x₁ p]
  constructor
  · exact fun hs ↦ hs _ (X.weight_piece_reflect h x₁ q hq.1)
  · intro hp i hi
    have hu : 2 * width I - i ≤ q := hq.2 (X.weight_piece_reflect h x₁ i hi)
    omega

variable (j : ℤ) (ht : X.WeightTop h j)

/-- Choose the occupied end of the line, not the nominal end of the window. -/
def weightLast : ℤ := (X.weight_first_of_top h x₁ j ht).choose
local notation "q₀" => X.weightLast h x₁ j ht

/-- The choice is intrinsic: it is the greatest element of the actual support. -/
theorem weightLast_spec :
    j + N₁ ≤ q₀ ∧ finrank ℂ ((Aₓ).piece q₀) = 1 ∧
      IsGreatest {i : ℤ | (Aₓ).piece i ≠ ⊥} q₀ := by
  have hs : j + N₁ ≤ q₀ ∧ finrank ℂ ((Aₓ).piece q₀) = 1 ∧
      IsLeast {i : ℤ | (Aₓ).piece i ≠ ⊥} (2 * width I - q₀) :=
    (X.weight_first_of_top h x₁ j ht).choose_spec
  obtain ⟨hcut, hl, hmin⟩ := hs
  refine ⟨hcut, hl, ?_, ?_⟩
  · change (Aₓ).piece q₀ ≠ ⊥
    intro he
    rw [he, finrank_bot] at hl
    contradiction
  · intro i hi
    have hu : 2 * width I - q₀ ≤ 2 * width I - i :=
      hmin.2 (X.weight_piece_reflect h x₁ i hi)
    omega

/-- The last rank-one step and the following zero step are the same at
all centres, including those outside the open sheet. -/
theorem weightLast_ranks (y : (Z₁).ratPt) :
    (𝒞 y).m.rankAtCenter q₀ = 1 ∧ (𝒞 y).m.rankAtCenter (q₀ + 1) = 0 := by
  obtain ⟨_, hl, hmax⟩ := X.weightLast_spec h x₁ j ht
  have hu : ∀ i : ℤ, q₀ < i → (Aₓ).piece i = ⊥ := by
    intro i hi
    by_contra hn
    exact hi.not_ge (hmax.2 hn)
  rw [X.weight_center_rank h q₀ y x₁, X.weight_center_rank h (q₀ + 1) y x₁,
    (𝒞 x₁).m.rankAtCenter_effective, (𝒞 x₁).m.rankAtCenter_effective,
    step_eq_last _ hu, above_last _ hu (show q₀ < q₀ + 1 by omega), finrank_bot]
  exact ⟨hl, rfl⟩

/-- In the witness form consumed by `windowBottomContract_at`, with no
assumption of full rank, no choice of a lower endpoint and no `WeightBounds`. -/
theorem weight_bottom_iff_last (p : ℤ) :
    (∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter p = k₀) ↔ p ≤ 2 * width I - q₀ := by
  have hc := X.weight_full_iff_of_last h x₁ (X.weightLast_spec h x₁ j ht).2.2 p
  exact ⟨fun ⟨y, hy⟩ ↦ (hc y).mp hy, fun hp ↦ ⟨x₁, (hc x₁).mpr hp⟩⟩

/-- Exact test for the original, possibly unsharp window. The right-hand
side is the number of arrows plus the part of the final plateau above it. -/
theorem weight_bottom_iff_length :
    (∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀) ↔
      2 * (q₀ - width I) ≤ N₁ + (q₀ - (j + N₁)) := by
  rw [X.weight_bottom_iff_last h x₁ j ht j]
  omega

/-- The nominal doubled height is necessary, the actual doubled height is
sufficient. The two bounds need not agree for a top step on a plateau. -/
theorem weight_bottom_length_bounds :
    ((∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀) → 2 * (j + N₁ - width I) ≤ N₁) ∧
    (2 * (q₀ - width I) ≤ N₁ → ∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter j = k₀) := by
  have hcut := (X.weightLast_spec h x₁ j ht).1
  have he := X.weight_bottom_iff_last h x₁ j ht j
  constructor
  · intro hf
    have hj := he.mp hf
    omega
  · intro hlen
    apply he.mpr
    omega

/-- Ending exactly at the occupied top still gives `WeightTop`. For this
placement the true height is both necessary and sufficient. -/
theorem weight_sharp_window_iff :
    X.WeightTop h (q₀ - N₁) ∧
    ((∃ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter (q₀ - N₁) = k₀) ↔
      2 * (q₀ - width I) ≤ N₁) := by
  refine ⟨⟨x₁, ?_⟩, ?_⟩
  · rw [Fin.val_last, sub_add_cancel]
    exact (X.weightLast_ranks h x₁ j ht x₁).1
  · rw [X.weight_bottom_iff_last h x₁ j ht (q₀ - N₁)]
    omega

variable (hb : X.WeightBounds h j) {y₀ : X.T.B.Z.ratPt}
  (hx : y₀.val.support ∉ (Set.range X.T.B.w.hom)ᶜ)
local notation "T₀" => X.weightFlag h j hb ht
local notation "zₓ" => Restriction.GeneralChart.t (𝒞 y₀) y₀
local notation "Φₓ" => Restriction.BoxMarking.periodAt (Restriction.GeneralChart.m (𝒞 y₀)) (zₓ)

include hx in
/-- Use the exact test on the original active arrows, without shifting the
window or assuming the vanishing of a differential. -/
theorem windowActive_bottom_of_length (hlen : 2 * (q₀ - width I) ≤ N₁ + (q₀ - (j + N₁))) :
    ∃ a : (T₀).block 0 y₀ →ₛₗ[fibreEval y₀] Cn k₀,
      ContractAt (Y := Z₁) (K := K₁) (P := (T₀).block 0) (B := (T₀).block (prev 0))
        (x := y₀) (Φₓ) (zₓ) j a (outgoing (Y := Z₁) (M := K₁) (T₀).block
          (fun r ↦ (X.windowActive h j hb ht r).glue) 0) := by
  exact (X.windowBottomContract_at h j hb ht (y₀ := y₀) hx
    (fun r ↦ (X.windowActive h j hb ht r).glue)
    ((X.weight_bottom_iff_length h x₁ j ht).mpr hlen)).2.2.2

#print axioms weight_full_iff_of_last
#print axioms weightLast
#print axioms weightLast_spec
#print axioms weightLast_ranks
#print axioms weight_bottom_iff_last
#print axioms weight_bottom_iff_length
#print axioms weight_bottom_length_bounds
#print axioms weight_sharp_window_iff
#print axioms windowActive_bottom_of_length
end Positive.Active.SelectedFrame.SectionModel
end
