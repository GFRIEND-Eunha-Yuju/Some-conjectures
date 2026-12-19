import TestBudget45
import TestNefLimit45
import TestNefPerturb45
import TestAmpleSq45
import TestRound45

/-! # From moving curves to the dual of the pseudo-effective cone in dimension two

Use a single rounded sequence for the square and both linear tests. No
positivity theorem about the square of a nef real class is assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active.Deng.SatSingular
open Surface44 DualCurve45 FixedLoss45
attribute [local instance] IsProjective.isProper
variable {X : Scheme.{0}} (π : X ⟶ Sp ℂ) [IsProjective π] [Smooth π] [IsIntegral X]
  (dim : topologicalKrullDim X = 2) {S : X.Line}
include π dim

/-- Test a real nef ray of positive square at once against a dual functional
and the divisor in the moving-curve condition. -/
theorem NonpositiveOnMoving.surface_strict_square (hm : NonpositiveOnMoving X S)
    (F : NOne X →ₗ[ℝ] ℝ) (hF : ∀ z ∈ pseudoeffective X, 0 ≤ F z)
    {z : NOne X} (hz : ∀ t : Numerical.Test X, 0 ≤ ev t z) (hq : 0 < pair π dim z z) :
    0 ≤ F z ∧ pair π dim (numClass S) z ≤ 0 := by
  obtain ⟨L,hL,lim⟩ := Round45.exists_strict_approx π z hz
  have pos := eventually_pair_self_pos π dim z L lim hq
  constructor
  · apply ge_of_tendsto (lim F)
    filter_upwards [pos] with n hn
    obtain ⟨k,hk,he⟩ := ((eventually_gt_atTop (0 : ℕ)).and
      (eventual_eff π dim (fun t ↦ (hL n t).le) hn)).exists
    have h := hF _ (mem_of_eff_smul _ he 1 zero_le_one)
    rw [one_smul,numClass_pow π,map_nsmul,nsmul_eq_mul] at h
    exact mul_nonneg (by positivity) (nonneg_of_mul_nonneg_right h (by exact_mod_cast hk))
  · apply le_of_tendsto (lim (pair π dim (numClass S)))
    filter_upwards [pos] with n hn
    rw [pair_symm π dim]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (moving_pair_line π dim hm (hL n) hn)

/-- The dual of the effective cone is represented by classes nonnegative on
all curve tests. This uses actual equations for all Cartier test curves. -/
theorem NonpositiveOnMoving.surface_dual (hm : NonpositiveOnMoving X S)
    (F : NOne X →ₗ[ℝ] ℝ) (hF : ∀ z ∈ pseudoeffective X, 0 ≤ F z) :
    F (numClass S) ≤ 0 := by
  obtain ⟨A,ha⟩ := IsProjective.exists_isVeryAmple π
  have hA := very_ample_sq_pos π dim ha
  let z := dualClass π dim F
  have hz (t : Numerical.Test X) : 0 ≤ ev t z := by
    obtain ⟨s,hc⟩ := cutLine_spec π dim t
    have he : Eff (cutLine π dim t) := ⟨s,hc.reg,_,gen_unit_of_ne hc.reg (fun e ↦
      (hc.regular (genericPoint X)).ne_zero (congrFun e _))⟩
    rw [show z = dualClass π dim F from rfl,ev_dualClass]
    simpa only [one_smul] using hF _ (mem_of_eff_smul _ he 1 zero_le_one)
  have ha' : 0 ≤ pair π dim z (numClass A) := by
    rw [show z = dualClass π dim F from rfl,pair_dualClass]
    simpa only [one_smul] using hF _ (mem_of_eff_smul _ ha.globallyGenerated.eff 1 zero_le_one)
  have ray (t : ℝ) (ht : 0 < t) (u : Numerical.Test X) : 0 ≤ ev u (z + t • numClass A) := by
    rw [map_add,map_smul,smul_eq_mul]
    exact add_nonneg (hz u) (mul_nonneg ht.le (ample_pos π ha u).le)
  have hq : 0 ≤ pair π dim z z := by
    apply pair_self_nonneg_of_perturb π dim z (numClass A) hA ha'
    intro t ht hq
    rw [show z = dualClass π dim F from rfl,pair_dualClass]
    exact (hm.surface_strict_square π dim F hF (ray t ht) hq).1
  rw [← pair_dualClass_right π dim]
  exact nonpos_of_perturb π dim z (numClass A) (pair π dim (numClass S)) hA ha' hq
    (fun t ht htq ↦ (hm.surface_strict_square π dim F hF (ray t ht) htq).2)

#print axioms NonpositiveOnMoving.surface_dual
end Positive.Active.Deng.SatSingular
end
