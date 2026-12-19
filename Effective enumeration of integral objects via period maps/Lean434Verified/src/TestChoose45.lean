import TestNefLower45
import TestLossGeom45
import TestFixed45
import TestStalk45

/-! On a smooth projective integral surface, positive square and strict
curve positivity supply sections whose multiplicities on *any fixed finite
family* stay bounded while the power of the line tends to infinity. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active.Deng.SatSingular.FixedLoss45
open Surface44 DualCurve45 Fixed45
attribute [local instance] IsProjective.isProper
variable {X : Scheme.{0}} (π : X ⟶ Sp ℂ) [IsProjective π] [Smooth π] [IsIntegral X]
  (dim : topologicalKrullDim X = 2) {D : X.Line}
include π dim

/-- The quadratic coefficient is positive; no uniformity in the initial
threshold as the line bundle varies is required. -/
theorem eventual_eff (hD : ∀ t : Numerical.Test X, 0 ≤ ev t (numClass D))
    (hsq : 0 < pair π dim (numClass D) (numClass D)) :
    ∀ᶠ n : ℕ in atTop, Eff (D ^ n) := by
  obtain ⟨c,low⟩ := NefLower45.nef_lower π dim D hD
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (2 * |c| / pair π dim (numClass D) (numClass D))),
    eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have lin := mul_lt_mul_of_pos_right ((div_lt_iff₀ hsq).mp hn) (show (0 : ℝ) < n by linarith)
  have err : c * ((n:ℝ) + 1) ≤ |c| * (n + (n:ℝ)) :=
    mul_le_mul (le_abs_self _) (by linarith) (by positivity) (abs_nonneg _)
  apply (eff_iff_hd π).mpr
  have pos : (0:ℝ) < hd π (D ^ n) := by linarith [low n]
  exact_mod_cast pos

/-- The powers to avoid are chosen *before* the degree `n` and the section.
This also treats the empty family, by effectivity for all large powers. -/
theorem bounded_sections (hD : ∀ t : Numerical.Test X, 0 < ev t (numClass D))
    (hsq : 0 < pair π dim (numClass D) (numClass D))
    (T : Finset (Numerical.Test X)) (s : Numerical.Test X → X.Raw)
    (hs : ∀ t, Cut t.i (cutLine π dim t) (s t)) :
    ∃ m : Numerical.Test X → ℕ, ∀ᶠ n : ℕ in atTop,
      ∃ a : X.Raw, (D ^ n).Reg a ∧ a ≠ 0 ∧
        ∀ t ∈ T, ¬ s t (curvePoint t) ^ m t ∣ a (curvePoint t) := by
  have hnef := fun t ↦ (hD t).le
  have he := eventual_eff π dim hnef hsq
  obtain ⟨k,hk,hek⟩ := ((eventually_gt_atTop (0 : ℕ)).and he).exists
  obtain ⟨c,low⟩ := NefLower45.nef_lower π dim D hnef
  choose m _ hm using fun t ↦ loss_of_effective_power π dim hD hk hek low (hs t)
  refine ⟨m, ?_⟩
  have hall : ∀ᶠ n : ℕ in atTop, ∀ t ∈ T, hd π (D^n / cutLine π dim t ^ m t) < hd π (D^n) :=
    (eventually_all_finite T.finite_toSet).mpr (fun t _ ↦ hm t)
  filter_upwards [he,hall] with n hn ht
  exact avoid_powers π T s m hn fun t h ↦ Stalk45.exists_not_dvd_of_hd_lt π (hs t) (ht t h)

#print axioms eventual_eff
#print axioms bounded_sections
end Positive.Active.Deng.SatSingular.FixedLoss45
end
