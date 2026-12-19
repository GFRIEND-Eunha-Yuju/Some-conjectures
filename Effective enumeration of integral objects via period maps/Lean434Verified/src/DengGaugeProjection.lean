import DengQuotBasis
import HiggsGeneralFlag

/-! # Logarithmic matrices from quotient columns in the actual gauged filtration

Take lifts of a basis of two consecutive subquotients on a smaller punctured
box. No flags on the axes, no change-of-winding formula for the columns and
no holomorphic orthogonal projections are required.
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
    (m : r.BoxMarking h a φ A ρ s) {δ : ℝ} {p : ℤ} {l l' : ℕ}

/-- Only the quotient-basis property in the single-valued gauged coordinates. -/
structure QuotColumns (m : r.BoxMarking h a φ A ρ s) (δ : ℝ) (p : ℤ) (l : ℕ) where
  v : Fin l → Cn n → Cn k
  hol : ∀ t ∈ sncBox A δ, ∀ j, AnalyticAt ℂ (v j) t
  mem : ∀ t ∈ sncBox A δ, ∀ j, v j t ∈ m.gauged p t
  ind : ∀ t ∈ sncBox A δ, LinearIndependent ℂ (fun j => (m.gauged (p+1) t).mkQ (v j t))
  span : ∀ t ∈ sncBox A δ, Submodule.span ℂ (Set.range (fun j => (m.gauged (p+1) t).mkQ (v j t))) =
    (m.gauged p t).map (m.gauged (p+1) t).mkQ

theorem gauged_mem_log {z : Cn n} (hz : z ∈ logBox A ρ) (p : ℤ) (v : Cn k) :
    v ∈ m.gauged p (logProjection A z) ↔ m.gaugeAt z v ∈ (m.q z).fil p :=
  (m.mem_gauged p v).trans (m.gaugeAt_mem_iff hz p v).symm

namespace QuotColumns
variable {m} (X : m.QuotColumns δ p l) (Y : m.QuotColumns δ (p-1) l')

def lift (j : Fin l) (z : Cn n) := m.gaugeAt z (X.v j (logProjection A z))

theorem lift_sec (hδ : 0 < δ) (hδρ : δ ≤ ρ) {z : Cn n} (hz : z ∈ logBox A δ) (j : Fin l) :
    IsSection (fun y => (m.q y).fil) z p (X.lift j) := by
  have ha := (X.hol _ (logProjection_mem hδ hz) j).comp (logProjection_analytic A z)
  refine ⟨(fullGauge_analytic m.commute m.character_unit A (g := id) analyticAt_id ha).1,?_⟩
  filter_upwards [(logBox_open A).mem_nhds hz] with w hw
  exact (m.gauged_mem_log (smaller_logBox hδ hδρ hw) p _).mp (X.mem _ (logProjection_mem hδ hw) j)

theorem lift_basis (hδ : 0 < δ) (hδρ : δ ≤ ρ) {z : Cn n} (hz : z ∈ logBox A δ) :
    LinearIndependent ℂ (fun j => (m.q z).Q p (X.lift j z)) ∧
      Submodule.span ℂ (Set.range (fun j => (m.q z).Q p (X.lift j z))) = (m.q z).grade p := by
  have ht := logProjection_mem hδ hz
  have hz' := smaller_logBox hδ hδρ hz
  exact projected_basis (m.q z) (m.gaugeAt z) (v := fun j => X.v j (logProjection A z))
    (m.gauged_mem_log hz' p) (m.gauged_mem_log hz' (p+1)) (X.mem _ ht) (X.ind _ ht) (X.span _ ht)

def projected (hδ : 0 < δ) (hδρ : δ ≤ ρ) : ProjectedFrame m.q A δ p l where
  lift := X.lift
  sec := fun _ hz => X.lift_sec hδ hδρ hz
  ind := fun _ hz => (X.lift_basis hδ hδρ hz).1
  span := fun _ hz => (X.lift_basis hδ hδρ hz).2

theorem deck (hδ : 0 < δ) (hδρ : δ ≤ ρ) : (X.projected hδ hδρ).Deck (Y.projected hδ hδρ) :=
  m.deck_of_gauge (smaller_logBox hδ hδρ) _ _ X.v Y.v (fun _ _ => rfl) (fun _ _ => rfl)

/-- The matrix is constructed in the geometric quotient bases. -/
def matrix (hδ : 0 < δ) (hδρ : δ ≤ ρ) (offset : Cn n) :=
  (X.projected hδ hδρ).downMatrix (Y.projected hδ hδρ) offset

theorem matrix_apply (hδ : 0 < δ) (hδρ : δ ≤ ρ) (offset : Cn n) (i : Fin n)
    {z : Cn n} (hz : z ∈ logBox A δ) (v : Cn l) :
    (Y.projected hδ hδρ).read z (X.matrix Y hδ hδρ offset i (logProjection A z) v) =
      Q478.Twelve.PolarizedDifferential.lowering m.q z (logVector A offset z i)
        ((X.projected hδ hδρ).read z v) := by
  rw [matrix,ProjectedFrame.downMatrix_proj _ _ (fun z hz => m.horiz z (smaller_logBox hδ hδρ hz))
    (X.deck Y hδ hδρ) _ _ hz,ProjectedFrame.raw_apply _ _ _ _ hz]

theorem matrix_analytic (hδ : 0 < δ) (hδρ : δ ≤ ρ) (offset : Cn n) (i : Fin n) (j : Fin l)
    {t : Cn n} (ht : t ∈ sncBox A δ) : AnalyticAt ℂ
      (fun y => X.matrix Y hδ hδρ offset i y (Pi.single j 1)) t :=
  (X.projected hδ hδρ).downMatrix_analytic (Y.projected hδ hδρ) hδ
    (fun z hz => m.horiz z (smaller_logBox hδ hδρ hz)) (X.deck Y hδ hδρ) offset i j ht

#print axioms lift_sec
#print axioms lift_basis
#print axioms deck
#print axioms matrix_apply
#print axioms matrix_analytic
end QuotColumns
end BoxMarking
end SelectedFrame.Restriction
end Positive.Active
end
