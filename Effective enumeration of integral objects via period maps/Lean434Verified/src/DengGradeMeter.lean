import DengGaugeProjection
import DengHolomorphicFrame

/-! # The actual graded norms on a punctured chart

Use the Hilbert coordinates of the Hodge form on each fibre. No boundedness
or analytic variation of these auxiliary identifications is required. The
same estimated matrix works near every point of the chart.
-/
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
namespace SelectedFrame.Restriction
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate Higgs.Plucker.Unipotent Higgs.Plucker.GeneralSNC
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 850000
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    {k : ℕ} (a : Cn k ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀))
local notation "N₀" => Commutant (J := J) G H F.A F.q F.i₀
local notation "E₀" => (ℂ ⊗[ℝ] N₀)
open Higgs.Plucker.Transverse Descent

namespace BoxMarking
variable {r h a} {n d : ℕ} {A : Finset (Fin n)} {A' : Finset (Fin d)}
    {ρ s ρ' s' : ℝ} {φ : Cn n → P.O.ratPt} {ψ : Cn d → P.O.ratPt}
    {m : r.BoxMarking h a φ A ρ s} {δ : ℝ} {p : ℤ} {l l' : ℕ}
namespace QuotColumns
variable (X : m.QuotColumns δ p l) (Y : m.QuotColumns δ (p-1) l')
    (hδ : 0 < δ) (hδρ : δ ≤ ρ)

def gradeMeter (hδ : 0 < δ) (hδρ : δ ≤ ρ) (t : Cn n) :
    Cn l →ₗ[ℂ] EuclideanSpace ℂ (Fin k) :=
  (hodgeMeter (m.q (logBranch A t))).comp ((X.projected hδ hδρ).read (logBranch A t))

theorem norm_gradeMeter (t : Cn n) (v : Cn l) :
    ‖X.gradeMeter hδ hδρ t v‖ = hodgeNorm (m.q (logBranch A t))
      ((X.projected hδ hδρ).read (logBranch A t) v) := norm_hodgeMeter _ _

variable {Z : SchFT ℂ} {D : Set Z.X} {U : Set Z.ratPt}

def metricOn (hδ : 0 < δ) (hδρ : δ ≤ ρ) (D : Set Z.X) (U : Set Z.ratPt)
    (c : Z.ratPt → Cn n) (q : OffOn D U) := X.gradeMeter hδ hδρ (c q.val.val)

/-- All entries, with the actual domain and codomain norms; no growth
bound or data on the divisor occurs among the hypotheses. -/
theorem matrix_near (hD : IsClosed D) (c : Z.ratPt → Cn n) (hc : HolOn c U)
    (hi : ∀ y ∈ U, c y ∈ interiorBox n δ)
    (ht : ∀ q : OffOn D U, c q.val.val ∈ sncBox A δ)
    (offset : Cn n) {y : Z.ratPt} (hy : y ∈ U) :
    ∀ i, HiggsNear (X.metricOn hδ hδρ D U c) (Y.metricOn hδ hδρ D U c) y
      (fun q => X.matrix Y hδ hδρ offset i (c q.val.val)) := by
  obtain ⟨ε,hε,hεδ⟩ := exists_between ((pi_norm_lt_iff hδ).mpr (hi y hy))
  have hp := (norm_nonneg _).trans_lt hε
  have hq : c y ∈ interiorBox n ε := (pi_norm_lt_iff hp).mp hε
  let w := fun q : OffOn D U => c q.val.val
  have hn : ∀ᶠ q in punctOn D y U, w q ∈ sncSubbox A ε ∧ HolAt w q := by
    have he := (hc hy).continuousAt.tendsto.comp ((punct_nhds D y).comp (punctOn_val D y U))
    filter_upwards [he.eventually (open_interiorBox.eventually_mem hq)] with q h
    exact ⟨fun i => ⟨(h i).le,(ht q i).2⟩,(hc q.property).comp (f := fun z : OffOn D U => z.val.val) (x := q) (hol_val_val q)⟩
  exact (X.projected hδ hδρ).downMatrix_near (Y.projected hδ hδρ)
    (m := X.metricOn hδ hδρ D U c) (n := Y.metricOn hδ hδρ D U c)
    hD hp hεδ (fun z hz => m.horiz z (smaller_logBox hδ hδρ hz))
    (X.deck Y hδ hδρ) offset hn
    (Eventually.of_forall fun _ => X.norm_gradeMeter hδ hδρ _)
    (Eventually.of_forall fun _ => Y.norm_gradeMeter hδ hδρ _)

#print axioms norm_gradeMeter
#print axioms matrix_near
end QuotColumns
end BoxMarking
end SelectedFrame.Restriction
end Positive.Active
end
