import DengOmittedGauge
import DengGaugeProjection

/-! # Ordinary directional derivative on a missing component

Work on the logarithmic cover.  Restricting to the normal line freezes the
entire gauge (not only its semisimple part).  The differential of the actual
quotient column then has the local equation as a scalar factor.  The formula
is on the punctured box; extending the coefficient as a germ is separate. -/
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
namespace Deng
variable {d k : ℕ} {A : Finset (Fin d)} {o z : Cn d} {i : Fin d}

theorem frozen_log_derivative (g : Cn d → Cn k ≃ₗ[ℂ] Cn k) (v : Cn d → Cn k)
    (hg : ∀ w : Cn d, (∀ j, j ≠ i → w j = z j) → g w = g z)
    (hf : DifferentiableAt ℂ (fun y => g y (v (logProjection A y))) z)
    (hv : DifferentiableAt ℂ v (logProjection A z)) (ho : ∀ j ∈ A, o j = 0) :
    fderiv ℂ (fun y => g y (v (logProjection A y))) z (logVector A o z i) =
      (o + logProjection A z) i • g z (fderiv ℂ v (logProjection A z) (Pi.single i 1)) := by
  let u := logVector A o z i
  let γ : ℂ → Cn d := fun s => z + s • u
  have hγ : HasDerivAt γ u 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℂ)).smul_const u).const_add z)
  have he : γ 0 = z := by simp [γ]
  have hh : HasFDerivAt (fun y => g y (v (logProjection A y)))
      (fderiv ℂ (fun y => g y (v (logProjection A y))) z) (γ 0) := he.symm ▸ hf.hasFDerivAt
  have hx := hh.comp_hasDerivAt 0 hγ
  have hp := (logProjection_analytic A (γ 0)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hγ
  rw [he] at hp
  have hdv : HasFDerivAt v (fderiv ℂ v (logProjection A z)) ((logProjection A ∘ γ) 0) := by
    rw [Function.comp_apply, he]; exact hv.hasFDerivAt
  have hv' := hdv.comp_hasDerivAt 0 hp
  have hy := (g z).toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt 0 hv'
  have hc : (fun y => g y (v (logProjection A y))) ∘ γ =
      (g z).toContinuousLinearEquiv ∘ (v ∘ (logProjection A ∘ γ)) := by
    funext s
    have hw : g (γ s) = g z := hg _ (fun j hj => by simp [γ,u,logVector,Pi.single_eq_of_ne hj])
    simp only [Function.comp_apply,hw]
    rfl
  rw [hc] at hx
  have h := hx.unique hy
  change _ = g z (fderiv ℂ v (logProjection A z) (fderiv ℂ (logProjection A) z (logVector A o z i))) at h
  rw [logVector_push ho] at h
  have hs (c : ℂ) : (Pi.single i c : Cn d) = c • (Pi.single i 1 : Cn d) := by
    ext j; by_cases hji : j = i <;> simp [hji]
  rw [hs, map_smul, map_smul] at h
  exact h

#print axioms frozen_log_derivative
end Deng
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

theorem lift_normal (hδ : 0 < δ) (hδρ : δ ≤ ρ) {z : Cn n} (hz : z ∈ logBox A δ)
    {o : Cn n} (ho : ∀ j ∈ A, o j = 0) {i : Fin n} (hi : m.transition i = 1) (j : Fin l) :
    fderiv ℂ (X.lift j) z (logVector A o z i) =
      (o + logProjection A z) i • m.gaugeAt z (fderiv ℂ (X.v j) (logProjection A z) (Pi.single i 1)) :=
  frozen_log_derivative m.gaugeAt (X.v j)
    (fun _ hw => fullGauge_eq_of_identity m.commute m.character_unit hi hw A)
    (X.lift_sec hδ hδρ hz j).hol.differentiableAt
    (X.hol _ (logProjection_mem hδ hz) j).differentiableAt ho

theorem matrix_normal (hδ : 0 < δ) (hδρ : δ ≤ ρ) {z : Cn n} (hz : z ∈ logBox A δ)
    {o : Cn n} (ho : ∀ j ∈ A, o j = 0) {i : Fin n} (hi : m.transition i = 1) (j : Fin l) :
    (Y.projected hδ hδρ).read z (X.matrix Y hδ hδρ o i (logProjection A z) (Pi.single j 1)) =
      (o + logProjection A z) i • (m.q z).Q (p-1)
        (m.gaugeAt z (fderiv ℂ (X.v j) (logProjection A z) (Pi.single i 1))) := by
  rw [X.matrix_apply Y hδ hδρ o i hz, ProjectedFrame.read_single]
  change lowering m.q z (logVector A o z i) ((m.q z).Q p (X.lift j z)) = _
  rw [lowering_section (m.horiz z (smaller_logBox hδ hδρ hz)) (X.lift_sec hδ hδρ hz j),
    X.lift_normal hδ hδρ hz ho hi j, map_smul]

#print axioms lift_normal
#print axioms matrix_normal
end QuotColumns
end BoxMarking
end SelectedFrame.Restriction
end Positive.Active
end
