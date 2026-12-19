import DengGradeMeter

/-! # Growth estimates for the quotient metric in a prolonged frame

Projection is contractive even though it need not depend holomorphically
on the base point. For the converse inequality we pull the projection back
through the full gauge and estimate a representative modulo the higher step.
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
namespace Deng
open Higgs.Plucker

theorem hodgeNorm_projection {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} (B : Flag M) (p : ℤ) (v : V) :
    hodgeNorm B (B.Q p v) ≤ hodgeNorm B v := by
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  by_cases he : i = p
  · subst i
    unfold Flag.mass
    rw [Q_on_grade B _ (B.Q_mem p v),ite_eq_left rfl,B.h_Q' v (B.Q_mem p v)]
  · refine le_trans (le_of_eq ?_) (B.mass_nonneg i v)
    unfold Flag.mass
    rw [Q_on_grade B _ (B.Q_mem p v),ite_eq_right he]
    simp

/-- Absorb a slow factor uniformly in the coefficient vector. -/
theorem Slow.uniform_subpolar {X W : Type*} {l : Filter X} {R K : X → ℝ}
    {V : W → ℝ} {F : X → W → ℝ} {b : ℝ} (hk : Slow l R K) (hb : b < 1)
    (hr : ∀ᶠ x in l, 0 < R x) (hf : ∀ x w, 0 ≤ F x w)
    (h : ∀ᶠ x in l, ∀ w, R x ^ b * V w ≤ K x * F x w) :
    ∃ α C : ℝ, α < 1 ∧ 0 < C ∧ ∀ᶠ x in l, ∀ w, V w ≤ (C * R x ^ (-α)) * F x w := by
  obtain ⟨ε,hε,hε'⟩ := exists_between (show (0 : ℝ) < 1-b by linarith)
  obtain ⟨C,hC,hc⟩ := hk ε hε
  refine ⟨ε+b,C,by linarith,hC,?_⟩
  filter_upwards [hc,h,hr] with x hx hv hrt w
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hrt b)
  refine (hv w).trans ((mul_le_mul_of_nonneg_right hx (hf x w)).trans_eq ?_)
  rw [← mul_assoc (R x ^ b),mul_left_comm (R x ^ b),← Real.rpow_add hrt,
    show b + -(ε+b) = -ε by ring]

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
    {m : r.BoxMarking h a φ A ρ s} {δ : ℝ} {p : ℤ} {l l' : ℕ}
namespace QuotColumns
variable (X : m.QuotColumns δ p l) (Y : m.QuotColumns δ (p-1) l')
    (hδ : 0 < δ) (hδρ : δ ≤ ρ)

theorem read_at_branch {t : Cn n} (ht : t ∈ sncBox A δ) (u : Cn l) :
    (X.projected hδ hδρ).read (logBranch A t) u =
      (m.q (logBranch A t)).Q p (m.gaugeAt (logBranch A t) (∑ j, u j • X.v j t)) := by
  simp only [ProjectedFrame.read,Fintype.linearCombination_apply,projected,lift,
    logProjection_branch ht,map_sum,map_smul]

theorem grade_single_le {t : Cn n} (ht : t ∈ sncBox A δ) (j : Fin l) :
    ‖X.gradeMeter hδ hδρ t (Pi.single j 1)‖ ≤
      hodgeNorm (m.q (logBranch A t)) (m.gaugeAt (logBranch A t) (X.v j t)) := by
  rw [X.norm_gradeMeter,ProjectedFrame.read_single]
  change hodgeNorm _ ((m.q _).Q p (m.gaugeAt _ (X.v j (logProjection A (logBranch A t))))) ≤ _
  rw [logProjection_branch ht]
  exact hodgeNorm_projection _ _ _

/-- The pulled-back projection is a representative of the *same* quotient
class, not a bound for a projection in the ungauged sup norm. -/
theorem grade_representative {t : Cn n} (ht : t ∈ sncBox A δ) (u : Cn l) :
    ∃ v : Cn k, (∑ j, u j • X.v j t) - v ∈ m.gauged (p+1) t ∧
      hodgeNorm (m.q (logBranch A t)) (m.gaugeAt (logBranch A t) v) =
        ‖X.gradeMeter hδ hδρ t u‖ := by
  let z := logBranch A t
  let w := (X.projected hδ hδρ).read z u
  have hgr : w ∈ (m.q z).grade p := (X.projected hδ hδρ).read_mem z u
  have hm : (∑ j, u j • X.v j t) ∈ m.gauged p t :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (X.mem t ht i)
  refine ⟨(m.gaugeAt z).symm w,?_,?_⟩
  · apply (m.mem_gauged _ _).mpr
    change m.gaugeAt z _ ∈ (m.q z).fil (p+1)
    rw [map_sub,LinearEquiv.apply_symm_apply]
    apply (projected_eq_iff (m.q z) ((m.mem_gauged _ _).mp hm) hgr.1).mp
    rw [Q_on_grade _ _ hgr,ite_eq_left rfl]
    exact (X.read_at_branch hδ hδρ ht u).symm
  · rw [LinearEquiv.apply_symm_apply,X.norm_gradeMeter]

#print axioms hodgeNorm_projection
#print axioms Slow.uniform_subpolar
#print axioms read_at_branch
#print axioms grade_single_le
#print axioms grade_representative
end QuotColumns
end BoxMarking
end SelectedFrame.Restriction
end Positive.Active
end
