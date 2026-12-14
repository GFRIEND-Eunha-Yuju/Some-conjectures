import Q474.Counter.ConcreteOrder
import OAI.NumberTheory.Transcendence.Arith.Place.Budget
import Mathlib.Tactic

open OAI.NumberTheory.Transcendence.Arith
open scoped NumberField
namespace Q474
variable {K ι : Type*} [Field K] [NumberField K] [Finite ι]

noncomputable def mass (x : ι → K) (z : K) (v : Place K) : ℝ :=
  v.weight * (Real.log (v.abvMax x) - Real.log (v.abv z))

theorem mass_sum (x : ι → K) (z : K) :
    ∑ᶠ v : Place K, mass x z v = Height.logHeight x / Module.finrank ℚ K := by
  have hs := Place.hasFiniteSupport_log_abvMax (Set.finite_range x)
  have hz : Function.HasFiniteSupport (fun v : Place K => Real.log (v.abv z)) := by
    have h := Place.hasFiniteSupport_log_abvMax (Set.finite_range (fun _ : Unit => z))
    simpa only [Place.abvMax,ciSup_const] using h
  have h₁ : Function.HasFiniteSupport (fun v : Place K => v.weight * Real.log (v.abvMax x)) :=
    hs.mul_right (fun v => v.weight)
  have h₂ : Function.HasFiniteSupport (fun v : Place K => v.weight * Real.log (v.abv z)) :=
    hz.mul_right (fun v => v.weight)
  simp only [mass, mul_sub]
  rw [finsum_sub_distrib h₁ h₂, Place.product_formula, sub_zero]
  exact (Place.logHeight_eq x (Set.finite_range x)).symm

theorem corrected_mass_sum (x : ι → K) (z : K) (b : Place K → ℝ)
    (hb : Function.HasFiniteSupport b) :
    ∑ᶠ v : Place K, (mass x z v + b v) =
      Height.logHeight x / Module.finrank ℚ K + ∑ᶠ v, b v := by
  have hz : Function.HasFiniteSupport (fun v : Place K => Real.log (v.abv z)) := by
    have h := Place.hasFiniteSupport_log_abvMax (Set.finite_range (fun _ : Unit => z))
    simpa only [Place.abvMax,ciSup_const] using h
  have h : Function.HasFiniteSupport (mass x z) := by
    have ht := ((Place.hasFiniteSupport_log_abvMax (Set.finite_range x)).sub hz).mul_right
      (fun v : Place K => v.weight)
    exact ht
  rw [finsum_add_distrib h hb, mass_sum]

omit [Finite ι] in
theorem finite_mass (x : ι → K) {z : K} (hz : z ≠ 0) (v : FinPlace K)
    (hx : (Place.fin v).abvMax x = 1) :
    mass x z (.fin v) =
      ((Counter.placeOrder v K).ord z : ℝ) *
        (Real.log v.asIdeal.absNorm / Module.finrank ℚ K) := by
  rw [mass,hx,Real.log_one,zero_sub, Place.abv_fin, v.abv_eq_step hz, Real.log_zpow,
    Place.weight, Place.deg_fin, ← v.step_pow_deg, Real.log_pow]
  change _ = ((-WithZero.log (v.valuation K z) : ℤ) : ℝ) * _
  rw [Int.cast_neg]
  ring

omit [Finite ι] in
theorem mass_with_error_nonneg (x : ι → K) {z : K} (hz : z ≠ 0)
    (v : Place K) (B : ℝ) (hb : 0 < B) (hx : 0 < v.abvMax x)
    (h : v.abv z ≤ B * v.abvMax x) :
    0 ≤ mass x z v + v.weight * Real.log B := by
  have he := Real.log_le_log (v.abv.pos hz) h
  rw [Real.log_mul hb.ne' hx.ne'] at he
  unfold mass
  rw [← mul_add]
  apply mul_nonneg
  · unfold Place.weight; positivity
  · linarith

end Q474
