import DengOmittedDerivative
import DengGradeBounds

/-! # A norm estimate for the *ungauged* coefficient on an omitted direction

Use transversality before cancelling the gauge.  Equality after Hodge
projection alone does not give equality modulo the upper filtration unless
both vectors are in the lower step. -/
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
open Higgs.Plucker Higgs.Plucker.GeneralSNC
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
namespace QuotColumns
open Q478.Twelve.PolarizedDifferential
variable {m} (X : m.QuotColumns δ p l) (Y : m.QuotColumns δ (p-1) l')
variable (hδ : 0 < δ) (hδρ : δ ≤ ρ) {o t : Cn n} {i : Fin n}

theorem matrix_normal_class (ht : t ∈ sncBox A δ) (ho : ∀ j ∈ A, o j = 0)
    (hi : m.transition i = 1) (j : Fin l) :
    (∑ u, X.matrix Y hδ hδρ o i t (Pi.single j 1) u • Y.v u t) -
      (o + t) i • fderiv ℂ (X.v j) t (Pi.single i 1) ∈ m.gauged (p-1+1) t := by
  let z := logBranch A t
  have hz : z ∈ logBox A δ := logBranch_mem ht
  have he : logProjection A z = t := logProjection_branch ht
  let v := X.matrix Y hδ hδρ o i t (Pi.single j 1)
  have hm : (∑ u, v u • Y.v u t) ∈ m.gauged (p-1) t :=
    Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (Y.mem t ht u)
  have hs := X.lift_sec hδ hδρ hz j
  have hd := all_sections (m.horiz z (smaller_logBox hδ hδρ hz)) (logVector A o z i) p (X.lift j)
    hs.hol hs.mem
  rw [X.lift_normal hδ hδρ hz ho hi j,he] at hd
  have eq := X.matrix_normal Y hδ hδρ hz ho hi j
  rw [he,Y.read_at_branch hδ hδρ ht] at eq
  apply (m.mem_gauged _ _).mpr
  rw [map_sub, map_smul]
  exact (projected_eq_iff (m.q z) ((m.mem_gauged _ _).mp hm) hd).mp (by rw [map_smul]; exact eq)

theorem matrix_normal_le (ht : t ∈ sncBox A δ) (ho : ∀ j ∈ A, o j = 0)
    (hi : m.transition i = 1) (j : Fin l) {B : ℝ}
    (hc : ∀ u : Cn l', ∀ v : Cn k, (∑ j, u j • Y.v j t) - v ∈ m.gauged (p-1+1) t →
      ‖u‖ ≤ B * ‖v‖) :
    ‖X.matrix Y hδ hδρ o i t (Pi.single j 1)‖ ≤
      B * ‖fderiv ℂ (X.v j) t (Pi.single i 1)‖ * ‖(o+t) i‖ := by
  have hb := hc _ _ (X.matrix_normal_class Y hδ hδρ ht ho hi j)
  rw [norm_smul,mul_comm ‖(o+t) i‖,← mul_assoc] at hb
  exact hb

#print axioms matrix_normal_class
#print axioms matrix_normal_le
end QuotColumns
end BoxMarking
end SelectedFrame.Restriction
end Positive.Active
end
