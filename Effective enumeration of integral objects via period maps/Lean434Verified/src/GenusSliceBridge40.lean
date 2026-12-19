import GenusCartier40
import GenusGlobal40
/-! # Cartier seeds on blocked intervals of the actual real-weight readings -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Bridge434.Jac Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.Analytic.Kahler OAI.NumberTheory.EffectiveVojta
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open Scheme.IdealSheafData
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active.Deng.AlgebraicBlocks.CartierSlice
variable {Y : SchFT ℂ} [IsProjective Y.π] [Smooth Y.π]
local notation "φ" => Y.π.anHolMap cxPt
local notation "𝓐" => HolSheaf Y.ratPt

/-- The divisors, projective embeddings and quotient models may depend on the
point. A model of the ambient bundle is not a field of this predicate. -/
def Seed (F : ModSh.{0,0,0} (HolSheaf Y.ratPt)) : Prop :=
  FinH1 (𝓐).holScalar F ∧ ∀ x : Y.ratPt,
    ∃ (ι : Type) (_ : Finite ι) (g : Y.X ⟶ PSpace ι) (_ : IsClosedImmersion (prod.lift Y.π g))
      (s : (𝓐).Raw) (hs : ((φ).lineMap (g.lineMap (PSpace.O1 ι))).Reg s),
      (∀ y, s y ≠ 0) ∧ s x ∈ IsLocalRing.maximalIdeal ((𝓐) x) ∧
      ∃ (A : ModSh.{0,0,0} Y.X.𝒪) (_ : A.FP) (v : ModSh.Map φ A (F.smulMap _ hs).range.quotient), v.IsBC

theorem Seed.span {F : ModSh.{0,0,0} (HolSheaf Y.ratPt)} (h : Seed (Y := Y) F) (hf : F.VB)
    (x : Y.ratPt) : FinitePresent.lineSpan F x = ⊤ := by
  obtain ⟨ι,hι,g,hg,s,hs,hne,hx,A,ha,v,hv⟩ := h.2 x
  exact span_from_model g x hf h.1 hs hne hx ha hv
end Positive.Active.Deng.AlgebraicBlocks.CartierSlice

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization PureFrameTate
open Deng Deng.MetricCocycle
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc FinitePatch.sm
  FinitePatch.irr FinitePatch.ne WindowCompletion.sm WindowCompletion.integral WindowCompletion.proj
  SelectedFrame.Restriction.top WindowCompletion.inc SheetModel.integral SheetModel.smooth
  SheetModel.proj IsProjective.isProper

namespace SelectedFrame.Restriction
open GriffithsPatch
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    (W : WindowCompletion P.O)
open Deng.AlgebraicBlocks Deng.AlgebraicBlocks.FinitePresent Deng.TorsionDet Deng.BlockRead Higgs
open scoped Deng.FilteredReadings
open Deng.AlgebraicBlocks.VBAlgebraize
section Adjacent
variable {r h W} {n l : ℕ} {D : W.T.X.Line}
    {T : r.Twisted W D l}
local notation "Δ" => T.B.boundary.divisor
local notation "𝓟" => OffOn Δ Set.univ
local notation "ℛ" i => r.degreeReadings h T.B n ((i : ℕ) : ℤ) Set.univ
open ImmersedPolarized Q478.Twelve.PolarizedDifferential
open Positive.Active.SelectedFrame.SectionModel.VBHigher
local notation "θ" i => degreeLogArrow (r := r) (h := h) (T := T) (n := n) i
local notation "κ₀" => logCotangent_vb T.B.active_snc

local notation "β₀" i => degreeContraction (r := r) (h := h) (T := T) (n := n) i

local notation "𝒞₁" i => ContractionCorankOne (r := r) (h := h) (T := T) (n := n) i

local notation "𝓜₁" j => ContractionImageMinor (r := r) (h := h) (T := T) (n := n) j

/-- A different entrance may be used for each blocked interval: neither
uniform corank bounds nor a slice model in every degree are needed. -/
def MixedSliceCuts : Prop :=
  ∀ a c : ℕ, a ≤ c → c ≤ r.graphP₀ h n →
    (∀ i, a ≤ i → i ≤ c → ∀ x : 𝓟, 1 < finrank ℂ ((ℛ i).valueSpace x)) →
    (∀ j, j+1 = a → ∃ y, ¬ FibreMinor (θ j) y) →
    (c < r.graphP₀ h n → ∃ y, ¬ FibreOnto (β₀ c) y) →
    (∃ j, j+1 = a ∧ 𝓜₁ j) ∨ (c < r.graphP₀ h n ∧ 𝒞₁ c) ∨
      (∃ i, a ≤ i ∧ i ≤ c ∧ (∃ x : 𝓟, finrank ℂ ((ℛ i).valueSpace x) = 2) ∧ 𝒞₁ i) ∨
      ∃ i, a ≤ i ∧ i ≤ c ∧ CartierSlice.Seed (Y := T.B.Z) (ℛ i).toMod

open private spanByIntervals from GenusSpan40

/-- The first failing interval cannot have any of the three new entrances. -/
theorem degreeReadings_span_of_mixed_slices
    (cuts : MixedSliceCuts (h := h) (T := T) (n := n)) :
    ∀ d ≤ r.graphP₀ h n, ∀ y, lineSpan (ℛ d).toMod y = ⊤ := by
  classical
  have hv (d : ℕ) (_ : d ≤ r.graphP₀ h n) : (ℛ d).toMod.VB := r.degreeReadings_vb_real h W T.B n (d : ℤ)
  refine spanByIntervals (r.graphP₀ h n) (fun i ↦ ∀ x : 𝓟, 1 < finrank ℂ ((ℛ i).valueSpace x))
    (fun i ↦ ∀ y, lineSpan (ℛ i).toMod y = ⊤) (fun j ↦ (∀ y, FibreMinor (θ j) y) ∨ 𝓜₁ j)
    (fun j ↦ (∀ y, FibreOnto (β₀ j) y) ∨ 𝒞₁ j) ?_ ?_ ?_ ?_
  · intro d hd hs
    obtain ⟨x,hx⟩ := not_forall.mp hs
    obtain ⟨A⟩ := (r.degreeReadings_model_iff h W T.B n (d : ℤ) x).mpr
      ⟨fun y _ ↦ hv d hd y, fun hbig ↦ (hx hbig).elim⟩
    exact analytic_span A.vb.fp A.bc
  · rintro d hd (hu | ⟨hc,hm⟩)
    · exact up (κ₀) (θ d) (hv (d+1) hd) (hv d hd.le) hu
    · exact up_on_range T.B.active_snc (κ₀) (β₀ (d+1)) (θ d) (hv (d+1) hd) (hv d hd.le)
        hc.1 hc.2 hm
  · rintro d hd (ho | hc)
    · exact down (κ₀) (θ d) (hv (d+1) hd) (hv d hd.le) ho
    · exact down_corank_one T.B.active_snc (κ₀) (θ d) (hv (d+1) hd) (hv d hd.le) hc.1 hc.2
  · intro a c hac hc hr hl hd
    rcases cuts a c hac hc hr (fun j hj ↦ not_forall.mp (fun hu ↦ hl j hj (.inl hu)))
        (fun ht ↦ not_forall.mp (fun ho ↦ hd ht (.inl ho))) with
      ⟨j,hj,hleft⟩ | ⟨ht,hright⟩ | ⟨i,hi,hi',⟨x,hx⟩,hrank⟩ | ⟨i,hi,hi',hs⟩
    · exact (hl j hj (.inr hleft)).elim
    · exact (hd ht (.inr hright)).elim
    · exact ⟨i,hi,hi',degreeReadings_span_rank_two (r := r) (h := h) (T := T) (n := n)
        (i := i) x hx (fun y _ ↦ hv i (hi'.trans hc) y) hrank⟩
    · exact ⟨i,hi,hi',hs.span (hv i (hi'.trans hc))⟩

/-- The result uses the original determinant inequality and the actual sheet. -/
theorem sheet_of_mixed_slices (hn : 0 < n) (he : Even n) (hl : r.graphP₀ h n ≤ l)
    (ha : UpperPower h W n D) (cuts : MixedSliceCuts (h := h) (T := T) (n := n))
    (hp : TerminalSlope (h := h) (T := T) (n := n)) :
    Big (canonical T.B.Z.π) ∧ r.HasSheet := by
  refine RoundedOrder.of_slope ((rounded_order_iff_intervals hn he hl ha).mpr ?_) hp
  rintro ⟨a,c,ha,hc,hi,_⟩
  obtain ⟨y,hy⟩ := (hi a le_rfl ha).2
  exact hy (degreeReadings_span_of_mixed_slices cuts a (ha.trans hc) y)

#print axioms sheet_of_mixed_slices
end Adjacent
end SelectedFrame.Restriction
end Positive.Active
end
