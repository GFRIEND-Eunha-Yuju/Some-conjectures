import GenusActiveRadius40
import GenusAnyFrame40

/-! # Metric estimates for arbitrary stored tensor columns

Both estimates are tested on the full complement. The forward estimate uses
only the active logarithms, whereas the inverse uses the full chart radius.
-/
noncomputable section
open Filter Topology Metric Module AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open PathGeneration HodgeAdapter TransverseOrders PolyDisc Deng
open Bridge434.Cech Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open OrderComparison Resolved PathGeneration.LocalSystem TransportAdapter
open BoundaryDetection LogPullback Higgs.Plucker Deng.GradeDet

namespace SelectedFrame.Restriction
open Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate Higgs.Plucker.Unipotent Higgs.Plucker.GeneralSNC
open Higgs.Plucker.Transverse Descent LocalFrames Deng.GradedFrame Higgs.Plucker.BaseGauge
open Deng.TensorBlocks Deng.GriffithsPower Deng.MetricCocycle
open scoped Deng.FilteredReadings
open private slow_logs_on_box from DengBoundaryMetricFrame
open private punctured_near radius_near from DengFilteredBoundaryBasis
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top WindowCompletion.inc SheetModel.smooth
  SheetModel.integral SheetModel.proj

variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    {Z : WindowCompletion P.O} {U : SchFT ℂ} {π : U ⟶ P.O} {d₀ : ℕ}
    (D : SheetModel π Z.j (AtlasArc F.B F.C.covering F.C.laws Z.j) d₀)
    (x : D.Z.ratPt) (W : Set D.Z.ratPt) (n : ℕ) (d : ℤ) {κ : Type} [Fintype κ]

local notation "N₀" => Commutant (J := J) G H F.A F.q F.i₀
local notation "k₀" => finrank ℂ (ℂ ⊗[ℝ] N₀)
local notation "Δ" => (Set.range D.w.hom)ᶜ
local notation "Δₐ" => D.boundary.divisor
local notation "I₀" => r.generalChart h D
local notation "Aₓ" => normalAxes (GeneralChart.n (I₀ x)) (CrossingChart.dim (GeneralChart.C (I₀ x)))
local notation "Oₓ" => Set.toFinset (GeneralChart.omittedAxes (I₀ x))
local notation "Kₓ" => (Aₓ) \ (Oₓ)
local notation "Qₓ" => r.boundaryFlag h D x
local notation "w₊" => weight (Finset.Ioc (0 : ℤ) (2 * width M))
local notation "u₊" => r.graphGradeRanks h
local notation "T₊" => Factors n (w₊) (u₊)
local notation "Cᵈ" => r.degreeReadings h D n d W
local notation "incₐ" => onActive D W
local notation "Lₓ" => r.boundaryStore h D x W n

/-- Transfer the two metric hypotheses of `anyFrame_free_dense` without
requiring the columns to be liftable or form a basis. The inverse constant
and exponent are unchanged. -/
theorem anyFrame_metric_transfer
    (v : κ → OffOn Δₐ W → PiTensorProduct ℂ (fun _ : T₊ ↦ Cn k₀))
    {D₁ B α : ℝ} {e : ℕ}
    (hf0 : ∀ᶠ q in punctOn Δ x W, ∀ j,
      tensorHodgeNorm (Qₓ q.val.val) (v j (incₐ q)) ≤
        D₁ * logs (Kₓ) ((I₀ x).t q.val.val) ^ e)
    (hi0 : ∀ᶠ q in punctOn Δ x W, ∀ u : κ → ℂ,
      ‖u‖ ≤ B * (∏ i ∈ (Aₓ), ‖(I₀ x).t q.val.val i‖) ^ (-α) *
        tensorHodgeNorm (Qₓ q.val.val) (∑ j, u j • v j (incₐ q))) :
    let cols := fun (j : κ) (p : OffOn Δₐ W) ↦ Lₓ p (v j p)
    (∀ j : κ, ∀ᶠ z in 𝓝 x, ∀ a : Equation Δₐ z,
      Slow (punctOn Δ z W) (fun q ↦ a.radius q.val.val)
        (fun q ↦ ‖(Cᵈ).metric (incₐ q) (cols j (incₐ q))‖)) ∧
    ∃ a : Equation Δ x, ∀ᶠ q in punctOn Δ x W, ∀ u : κ → ℂ,
      ‖u‖ ≤ B * a.radius q.val.val ^ (-α) *
        ‖∑ j, u j • (Cᵈ).metric (incₐ q) (cols j (incₐ q))‖ := by
  dsimp only
  let I := I₀ x
  constructor
  · intro j
    obtain ⟨b,he⟩ := I.active_equation (r.generalLogData h D x)
    filter_upwards [radius_near b,he.eventually_nhds,punctured_near hf0,
      I.C.open_patch.eventually_mem I.C.mem_patch] with z hz hez hfz hp a
    obtain ⟨b',hb'⟩ := hz
    have hn := (punct_nhds Δ z).comp (punctOn_val Δ z W)
    have ha : Tendsto (fun q : OffOn Δ W ↦ q.val.val) (punctOn Δ z W) (away Δₐ z) :=
      (punct_val Δₐ z).comp ((punctOn_val Δₐ z W).comp (punctOn_forget D.active_subset_w z W))
    rw [Slow.equation_iff_of_tendsto ha D.active_snc.isClosed a b',hb']
    have hpatch := hn.eventually (I.C.open_patch.eventually_mem hp)
    have ht : ∀ᶠ q in punctOn Δ z W, I.t q.val.val ∈ sncBox (Kₓ) I.C.radius := by
      filter_upwards [hpatch] with q hq i
      have hi := (I.at_off hq q.val.property).1 i
      exact ⟨hi.1,fun hmem ↦ hi.2 (Finset.mem_sdiff.mp hmem).1⟩
    have hpos : 0 < max D₁ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hk : Slow (punctOn Δ z W) (fun q ↦ b.radius q.val.val)
        (fun q ↦ max D₁ 1 * logs (Kₓ) (I.t q.val.val) ^ e) := by
      intro ε hε
      obtain ⟨A,hA,hbound⟩ := slow_logs_on_box (t := fun q : OffOn Δ W ↦ I.t q.val.val)
        ht hpos e ε hε
      refine ⟨A,hA,?_⟩
      filter_upwards [hn.eventually hez,hbound] with q hq hbq
      simp only [Function.comp_apply] at hq
      rw [hq]
      exact hbq
    apply hk.mono
    filter_upwards [hfz,hpatch] with q hq hqp
    rw [r.boundaryStore_metric h D x W n d (q := incₐ q) q.val.property hqp]
    exact (hq j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (pow_nonneg (zero_le_one.trans (one_le_logs _ _)) e))
  · obtain ⟨a,ha⟩ := r.generalChart_equations h D x x I.C.mem_patch
    refine ⟨a,?_⟩
    have hn := (punct_nhds Δ x).comp (punctOn_val Δ x W)
    filter_upwards [hi0,hn.eventually (I.C.open_patch.eventually_mem I.C.mem_patch)] with q hq hp u
    have he := r.boundaryStore_metric h D x W n d (q := incₐ q) q.val.property hp
      (∑ j, u j • v j (incₐ q))
    simp only [map_sum,map_smul] at he
    rw [ha q.val.val hp,he]
    exact hq u

#print axioms anyFrame_metric_transfer
end SelectedFrame.Restriction
end Positive.Active
end
