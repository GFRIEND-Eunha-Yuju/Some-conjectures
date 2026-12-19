import DengGradeBottom
import DengWindowWeights

/-! # The supported bottom of the actual weight window (§4.3)

Reflect the support of the effective centralizer, not the nominal range of
its model. In particular, a bound on the width of the original filtration
can suffice even when the first index of the window is strictly positive.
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

/-- Complex conjugation carries a nonzero vector to a nonzero vector. -/
theorem weight_piece_reflect (p : ℤ) (hp : (Aₓ).piece p ≠ ⊥) :
    (Aₓ).piece (2 * width I - p) ≠ ⊥ := by
  intro he
  apply hp
  apply bot_unique
  intro w hw
  have hw' := (PureFrameTate.conjugate F.C h z₀ p w).mpr hw
  rw [he, Submodule.mem_bot] at hw'
  change w = 0
  exact (bar_bar w).symm.trans ((congrArg (bar N₀) hw').trans (map_zero _))

/-- An exact single upper-step test for the lower support bound, including gaps. -/
theorem weight_support_iff_reflected (p : ℤ) :
    (∀ i : ℤ, (Aₓ).piece i ≠ ⊥ → p ≤ i) ↔
      (𝒞 x₁).m.rankAtCenter (2 * width I - p + 1) = 0 := by
  rw [(𝒞 x₁).m.rankAtCenter_effective, Submodule.finrank_eq_zero]
  constructor
  · intro hmin
    refine bot_unique (iSup₂_le fun i hi ↦ ?_)
    by_contra hn
    have hle := hmin _ (X.weight_piece_reflect h x₁ i (fun e ↦ hn e.le))
    omega
  · intro hz i hi
    by_contra! hlt
    exact X.weight_piece_reflect h x₁ i hi (bot_unique (((Aₓ).piece_le_step
      (show 2 * width I - p + 1 ≤ 2 * width I - i by omega)).trans hz.le))

/-- The support test is equivalent to fullness, without any extension bounds. -/
theorem weight_support_iff_full (p : ℤ) :
    (∀ i : ℤ, (Aₓ).piece i ≠ ⊥ → p ≤ i) ↔ (𝒞 x₁).m.rankAtCenter p = k₀ := by
  constructor
  · intro hs
    apply (𝒞 x₁).rankAtCenter_of_support
    intro i hi
    apply hs i
    intro he
    have hj := (𝒞 x₁).m.rankAtCenter_jump i
    rw [he, finrank_bot] at hj
    exact (Nat.sub_pos_of_lt hi).ne' hj
  · intro hf i hi
    rw [(𝒞 x₁).m.rankAtCenter_effective] at hf
    have hall : (Aₓ).step p = ⊤ := Submodule.eq_top_of_finrank_eq hf
    by_contra! hlt
    apply hi
    apply bot_unique
    intro w hw
    have hz := (Aₓ).proj_below hlt (x := w) (by rw [hall]; trivial)
    rw [HodgeGrading.proj_piece _ _ _ w hw, ite_eq_left rfl] at hz
    exact hz

variable (j : ℤ) (hb : X.WeightBounds h j) (ht : X.WeightTop h j)
local notation "T₀" => X.weightFlag h j hb ht

include ht in
/-- The top step may lie on a plateau. Reflect its last occupied index to
find the genuine first occupied index, rather than reflecting the cutoff. -/
theorem weight_first_of_top :
    ∃ q : ℤ, j + ((l+1 : ℕ) : ℤ) ≤ q ∧ finrank ℂ ((Aₓ).piece q) = 1 ∧
      IsLeast {i : ℤ | (Aₓ).piece i ≠ ⊥} (2 * width I - q) := by
  obtain ⟨y,hy⟩ := ht
  have hr := (X.weight_center_rank h _ x₁ y).trans hy
  rw [Fin.val_last, (𝒞 x₁).m.rankAtCenter_effective] at hr
  obtain ⟨q,hq,_,hz,hl⟩ := last_of_line _ (step_bounds F.C h z₀).2 hr
  have hn : (Aₓ).piece q ≠ ⊥ := by
    intro e
    rw [e, finrank_bot] at hl
    contradiction
  refine ⟨q,hq,hl,X.weight_piece_reflect h x₁ q hn,?_⟩
  have he : (𝒞 x₁).m.rankAtCenter (2 * width I - (2 * width I - q) + 1) = 0 := by
    rw [show 2 * width I - (2 * width I - q) + 1 = q+1 by omega,
      (𝒞 x₁).m.rankAtCenter_effective, hz, finrank_bot]
  intro i hi
  exact (X.weight_support_iff_reflected h x₁ (2 * width I - q)).mpr he i hi

include ht in
/-- If the number of arrows covers twice the original Hodge spread, even
an unsharp choice of top line leaves no nonzero grades below the window. -/
theorem weight_support_of_ends {i : J.obj.ratPt} (hi : F.C.Z.proj z₀ ∈ F.A i)
    {u v : ℤ} (hu : (F.q i (F.C.Z.proj z₀)).fil u = ⊤)
    (hv : (F.q i (F.C.Z.proj z₀)).fil (v+1) = ⊥)
    (hlen : 2 * (v-u) ≤ ((l+1 : ℕ) : ℤ)) : ∀ p : ℤ, (Aₓ).piece p ≠ ⊥ → j ≤ p := by
  obtain ⟨y,hy⟩ := ht
  have hr := (X.weight_center_rank h _ x₁ y).trans hy
  rw [Fin.val_last] at hr
  have hupp : j + ((l+1 : ℕ) : ℤ) ≤ width I + (v-u) := by
    by_contra! hlt
    rw [(𝒞 x₁).m.rankAtCenter_above hi hu hv hlt] at hr
    exact Nat.zero_ne_one hr
  exact (X.weight_support_iff_reflected h x₁ j).mpr
    ((𝒞 x₁).m.rankAtCenter_above hi hu hv (by omega))

variable {y₀ : X.T.B.Z.ratPt} (hx : y₀.val.support ∉ (Set.range X.T.B.w.hom)ᶜ)
local notation "zₓ" => Restriction.GeneralChart.t (𝒞 y₀) y₀
local notation "Φₓ" => Restriction.BoxMarking.periodAt (Restriction.GeneralChart.m (𝒞 y₀)) (zₓ)

include hx in
/-- Applies both to `windowArrows ... t` and to the chosen `windowActive`.
The support is tested at just one centre of the untruncated variation. -/
theorem windowArrows_bottom_of_support (d : (T₀).Arrows D₁)
    (hs : ∀ i : ℤ, (Aₓ).piece i ≠ ⊥ → j ≤ i) :
    ∃ a : (T₀).block 0 y₀ →ₛₗ[fibreEval y₀] Cn k₀,
      ContractAt (Y := Z₁) (K := K₁) (P := (T₀).block 0) (B := (T₀).block (prev 0))
        (x := y₀) (Φₓ) (zₓ) j a
        (outgoing (Y := Z₁) (M := K₁) (T₀).block (fun i ↦ (d i).glue) 0) := by
  exact (X.windowBottomContract_at h j hb ht (y₀ := y₀) hx (fun i ↦ (d i).glue)
    ⟨x₁, (X.weight_support_iff_full h x₁ j).mp hs⟩).2.2.2

include hx in
/-- The actual active arrows, with no support, full-rank or lowering hypothesis. -/
theorem windowActive_bottom_of_ends {i : J.obj.ratPt} (hi : F.C.Z.proj z₀ ∈ F.A i)
    {u v : ℤ} (hu : (F.q i (F.C.Z.proj z₀)).fil u = ⊤)
    (hv : (F.q i (F.C.Z.proj z₀)).fil (v+1) = ⊥)
    (hlen : 2 * (v-u) ≤ ((l+1 : ℕ) : ℤ)) :
    ∃ a : (T₀).block 0 y₀ →ₛₗ[fibreEval y₀] Cn k₀,
      ContractAt (Y := Z₁) (K := K₁) (P := (T₀).block 0) (B := (T₀).block (prev 0))
        (x := y₀) (Φₓ) (zₓ) j a (outgoing (Y := Z₁) (M := K₁) (T₀).block
          (fun r ↦ (X.windowActive h j hb ht r).glue) 0) := by
  exact X.windowArrows_bottom_of_support h x₁ j hb ht (y₀ := y₀) hx
    (X.windowActive h j hb ht) (X.weight_support_of_ends h x₁ j ht hi hu hv hlen)

#print axioms weight_piece_reflect
#print axioms weight_support_iff_reflected
#print axioms weight_support_iff_full
#print axioms weight_first_of_top
#print axioms weight_support_of_ends
#print axioms windowArrows_bottom_of_support
#print axioms windowActive_bottom_of_ends
end Positive.Active.SelectedFrame.SectionModel
end
