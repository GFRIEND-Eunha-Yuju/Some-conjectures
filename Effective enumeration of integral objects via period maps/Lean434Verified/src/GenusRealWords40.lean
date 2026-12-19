import GenusMixedMetric40
import GenusActiveWords40
import GenusTwistHol40
/-! # A single rounded tensor frame for the actual boundary chart -/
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

/-- No correction is applied to the individual lifts. The correction of an
entire word will be a single scalar which may have poles on the boundary. -/
def rawWord {δ : Pₓ → ℝ} (X : ∀ p : Pₓ, (Iₓ).m.QuotColumns (δ p) p.val (ℓₓ p.val)) (j : J₊) (q : OffOn Δₐ W) : V₊ :=
  PiTensorProduct.tprod ℂ fun i ↦
    (Qₓ q.val.val).Q (j.val i).1.val ((Iₓ).m.gaugeAt ((zₓ) q.val.val)
      ((X (j.val i).1).v (j.val i).2 ((Iₓ).t q.val.val)))

/-- Simultaneous existence of all quotient frames and their integer word
orders. The radius on the right is the full radius, not the active one. -/
theorem real_word_frame :
    ∃ δ : Pₓ → ℝ, (∀ p, 0 < δ p) ∧ (∀ p, δ p ≤ (Iₓ).C.radius) ∧ ∃
      (X : ∀ p : Pₓ, (Iₓ).m.QuotColumns (δ p) p.val (ℓₓ p.val)) (g : (J₊) → Nₓ → ℤ) (L : ℝ) (e : ℕ) (B α : ℝ),
      0 < L ∧ 0 < B ∧ α < 1 ∧ ∀ᶠ q in punctOn Δ x W,
        let v := fun j ↦ (Iₓ).axisTwist (g j) (incₐ q) • r.rawWord h D x W n d X j (incₐ q)
        (∀ j, tensorHodgeNorm (Qₓ q.val.val) (v j) ≤ L * logs (Kₓ) ((Iₓ).t q.val.val) ^ e) ∧
        ∀ u : J₊ → ℂ, ‖u‖ ≤ B * (∏ i ∈ (Aₓ), ‖(Iₓ).t q.val.val i‖) ^ (-α) *
          tensorHodgeNorm (Qₓ q.val.val) (∑ j, u j • v j) := by
  let I := I₀ x
  have sub : (Oₓ) ⊆ (Aₓ) := by
    intro j hj
    obtain ⟨u,_,rfl⟩ := Set.mem_toFinset.mp hj
    exact Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩
  have hid : ∀ j ∈ (Oₓ), I.m.transition j = 1 := by
    intro j hj
    obtain ⟨u,hu,rfl⟩ := Set.mem_toFinset.mp hj
    exact I.omitted_transition u hu
  choose δ hδ hle X χ L e hL he using fun p : Pₓ ↦ I.m.mixed_metric p.val sub hid
  let w : J₊ ↪ ((T₊) → r.boundaryLetter h D x (Sₓ)) := ⟨Subtype.val,Subtype.val_injective⟩
  let ψ := fun a : r.boundaryLetter h D x (Sₓ) ↦ (χ a.1 a.2).val
  let t := fun q : OffOn Δ W ↦ I.t q.val.val
  let Q := fun q : OffOn Δ W ↦ Qₓ q.val.val
  let E := fun (p : Pₓ) (i : Fin (ℓₓ p.val)) (q : OffOn Δ W) ↦
    (Q q).Q p.val (I.m.gaugeAt ((zₓ) q.val.val) ((X p).v i (t q)))
  have ht := GeneralChart.tendsto_box I W
  have hu : ∀ᶠ q in punctOn Δ x W, t q ∈ sncSubbox (Aₓ) 1 := by
    apply ht.eventually
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ one_pos)] with y hy hb i
    rw [Metric.mem_ball,dist_zero_right] at hb
    exact ⟨(norm_le_pi_norm y i).trans hb.le,(hy i).2⟩
  obtain ⟨D',k,B,α,hD,hB,hα,hb⟩ := BoundaryMetric.rounded_active_estimates
    (S := Sₓ) (r := fun p ↦ ℓₓ p.val) (Aₓ) (Oₓ) t hu Q ψ E
    (fun p ↦ ⟨L p,e p,hL p,ht.eventually (he p)⟩) w
  let g := fun (j : J₊) (a : Nₓ) ↦ (-⌊∑ i, GeneralSNC.weight (ψ (w j i) a)⌋ : ℤ)
  exact ⟨δ,hδ,hle,X,g,D',k,B,α,hD,hB,hα,hb⟩

end SelectedFrame.Restriction
end Positive.Active
end
