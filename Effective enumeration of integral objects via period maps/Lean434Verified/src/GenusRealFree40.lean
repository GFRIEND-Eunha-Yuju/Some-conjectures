import GenusRealWords40
import GenusMetricTransfer40
import GenusAnyLift40
import GenusWordBasis40
import GenusAnyFrame40
/-! # Local freeness at arbitrary mixed crossings for every real spectrum -/
noncomputable section
open Filter Topology Metric Module AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open scoped Classical TensorProduct
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open PathGeneration HodgeAdapter TransverseOrders PolyDisc Deng
open Bridge434.Cech Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open OrderComparison Resolved PathGeneration.LocalSystem TransportAdapter
open BoundaryDetection LogPullback
open Higgs.Plucker Deng.GradeDet
set_option autoImplicit false
set_option maxRecDepth 4096

namespace SelectedFrame.Restriction
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate Higgs.Plucker.Unipotent Higgs.Plucker.GeneralSNC
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
local notation "N₀" => Commutant (J := J) G H F.A F.q F.i₀
local notation "E₀" => (ℂ ⊗[ℝ] N₀)
open Higgs.Plucker.Transverse Descent
open LocalFrames Deng.GradedFrame
open private slow_logs_on_box GeneralChart.tendsto_box from DengBoundaryMetricFrame
attribute [local instance] charsFintype WindowCompletion.inc SheetModel.smooth SheetModel.integral
  SheetModel.proj
open Higgs.Plucker.BaseGauge
variable {Z : WindowCompletion P.O} {U : SchFT ℂ} {π : U ⟶ P.O} {d₀ : ℕ}
    (D : SheetModel π Z.j (AtlasArc F.B F.C.covering F.C.laws Z.j) d₀)
local notation "k₀" => finrank ℂ E₀
local notation "Δ" => (Set.range D.w.hom)ᶜ
local notation "𝒜" => r.generalSystem h D
local notation "I₀" => r.generalChart h D
open Higgs.Plucker.BaseGauge
variable (x : D.Z.ratPt)
local notation "Aₓ" => normalAxes (GeneralChart.n (I₀ x)) (CrossingChart.dim (GeneralChart.C (I₀ x)))
local notation "zₓ" => fun y ↦ logBranch (Aₓ) (GeneralChart.t (I₀ x) y)
open Deng.TensorBlocks Deng.GriffithsPower Deng.MetricCocycle
open scoped Deng.FilteredReadings
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 600000
local notation "aₓ" => (LinearEquiv.symm (Basis.equivFun (finBasis ℂ E₀)) : Cn k₀ ≃ₗ[ℂ] E₀)
local notation "𝓘" => r.ResolvedPluckerChart h D
local notation "E₁" => chartSpace G b F.A F.q F.i₀
local notation "Δₐ" => D.boundary.divisor
local notation "eF" => r.boxToFlat h D x
local notation "ℓₓ" => r.boundaryRank h D x
local notation "Sₓ" => r.boundarySteps h D x


set_option maxHeartbeats 4200000
local notation "Qₓ" => r.boundaryFlag h D x
local notation "eₓ" => r.boundaryColumn h D x
local notation "vₓ" => r.boundaryTensorColumn h D x
local notation "Jₓ" => r.boundaryWords h D x
variable (W : Set D.Z.ratPt)
variable (n : ℕ) (d : ℤ)
local notation "w₊" => weight (Finset.Ioc (0 : ℤ) (2 * width M))
local notation "u₊" => r.graphGradeRanks h
local notation "T₊" => Factors n (w₊) (u₊)
local notation "J₊" => r.boundaryWords h D x (T₊) d
local notation "Cᵈ" => r.degreeReadings h D n d W
local notation "bₓ" => r.boundaryReading h D x W n d
local notation "incₐ" => onActive D W
local notation "Lₓ" => r.boundaryStore h D x W n
local notation "E₊" => Flat (sizeAt n (w₊) (u₊)) E₁
local notation "Oₓ" => Set.toFinset (GeneralChart.omittedAxes (I₀ x))
local notation "Kₓ" => (Aₓ) \ (Oₓ)
local notation "Iₓ" => (I₀ x)
local notation "Nₓ" => Fin (GeneralChart.n (Iₓ) + CrossingChart.dim (GeneralChart.C (Iₓ)))
local notation "Pₓ" => ↥(Sₓ)
local notation "V₊" => PiTensorProduct ℂ (fun _ : T₊ ↦ Cn k₀)
/-- The uncorrected mixed columns are a basis, and multiplying by the integral
word monomials preserves this and the actual filtered lifts off the divisor. -/
theorem real_word_lifts {δ : Pₓ → ℝ}
    (X : ∀ p : Pₓ, (Iₓ).m.QuotColumns (δ p) p.val (ℓₓ p.val))
    (hδ : ∀ p, 0 < δ p) (hle : ∀ p, δ p ≤ (Iₓ).C.radius) (g : (J₊) → Nₓ → ℤ) :
    let cols := fun (j : J₊) (p : OffOn Δₐ W) ↦ Lₓ p
      ((Iₓ).axisTwist (g j) p • r.rawWord h D x W n d X j p)
    ∀ᶠ q in punctOn Δ x W, ∃ B : Basis (J₊) ℂ ((Cᵈ).valueSpace (incₐ q)),
      ∀ j, (B j).val = cols j (incₐ q) ∧ (Cᵈ).LiftAt (cols j) (incₐ q) := by
  let b := r.mixedReading h D x X W n d
  have hn := (punct_nhds Δ x).comp (punctOn_val Δ x W)
  filter_upwards [hn.eventually ((Iₓ).C.open_patch.eventually_mem (Iₓ).C.mem_patch),
    r.boundaryWords_basis_of_quotColumns h D x W n d X hδ hle,
    r.mixedReading_liftAt h D x X W n d (fun p ↦ ⟨hδ p,hle p⟩)] with q hp hb hl
  obtain ⟨B,hB⟩ := hb
  have hc := FilteredReadings.liftAt_basis_hol_smul (C := Cᵈ) (v := b) (p := incₐ q)
    (fun i ↦ (Iₓ).axisTwist (g i))
    (fun i ↦ (Iₓ).axisTwist_full (g i) (incₐ q) hp q.val.property)
    ⟨B,fun j ↦ ⟨hB j,hl j⟩⟩
  simp only [map_smul]
  exact hc

/-- Actual freeness, not just pointwise bases. The unitary eigenvalues may
have arbitrary real weights, and omitted and active axes may intersect. -/
theorem degreeReadings_free_real (hw : IsOpen W) (hx : x ∈ W) :
    (Cᵈ).toMod.FreeAt x (J₊) := by
  obtain ⟨δ,hδ,hle,X,g,L,e,B,α,hL,hB,hα,hv⟩ := r.real_word_frame h D x W n d
  let v := fun (j : J₊) (p : OffOn Δₐ W) ↦
    (Iₓ).axisTwist (g j) p • r.rawWord h D x W n d X j p
  obtain ⟨hf,a,hi⟩ := r.anyFrame_metric_transfer h D x W n d v
    (D₁ := L) (e := e) (B := B) (α := α) (hv.mono fun _ hq ↦ hq.1) (hv.mono fun _ hq ↦ hq.2)
  exact r.anyFrame_free_dense h D x W n d (fun j p ↦ Lₓ p (v j p)) hw hx
    (r.real_word_lifts h D x W n d X hδ hle g) hf a hα hB hi

theorem degreeReadings_vbAt_real (hw : IsOpen W) (hx : x ∈ W) : (Cᵈ).toMod.VBAt x :=
  (r.degreeReadings_free_real h D x W n d hw hx).vbAt

end SelectedFrame.Restriction
end Positive.Active
end
