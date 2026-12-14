import Q474.HeightBudget
import OAI.NumberTheory.Transcendence.Arith.Place.Value
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-! The places at which a positive integer index vanishes on reduction.
Ramification never increases their total truncated weight. -/

open OAI.NumberTheory.Transcendence.Arith Finset
open scoped NumberField Classical

namespace Q474.Counter
variable {K : Type*} [Field K] [NumberField K]

theorem index_reduces_to_zero (v : FinPlace K) (m : ℕ) :
    v.valuation K (m : K) < 1 ↔ (m : 𝓞 K) ∈ v.asIdeal := by
  have h : v.valuation K (algebraMap (𝓞 K) K (m : 𝓞 K)) = v.intValuation (m : 𝓞 K) :=
    v.valuation_of_algebraMap (K := K) _
  rw [map_natCast (algebraMap (𝓞 K) K)] at h
  rw [h, v.intValuation_lt_one_iff_mem]

theorem finite_nonunits {a : K} (ha : a ≠ 0) :
    {v : FinPlace K | v.valuation K a ≠ 1}.Finite := by
  have h : ∀ᶠ v : FinPlace K in Filter.cofinite, v.valuation K a = 1 := by
    filter_upwards [Place.eventually_iff_fin.mp (Place.eventually_one ha)] with v hv
    rw [← map_one (v.valuation K), le_antisymm_iff, ← v.abv_le_iff, ← v.abv_le_iff,
      ← le_antisymm_iff, map_one]
    exact hv
  exact Filter.eventually_cofinite.mp h

noncomputable def indexPlaces (T : Finset (FinPlace K)) (m : ℕ) (hm : 0 < m) :
    Finset (FinPlace K) :=
  (finite_nonunits (show (m : K) ≠ 0 by exact_mod_cast hm.ne')).toFinset \ T

theorem mem_indexPlaces (T : Finset (FinPlace K)) (m : ℕ) (hm : 0 < m)
    (v : FinPlace K) :
    v ∈ indexPlaces T m hm ↔ v.valuation K (m : K) ≠ 1 ∧ v ∉ T := by
  simp [indexPlaces]

theorem index_weight (m : ℕ) (hm : 0 < m) (V : Finset (FinPlace K))
    (hv : ∀ v ∈ V, v.valuation K (m : K) < 1) :
    ∑ v ∈ V, primeWeight v ≤ Real.log m := by
  have hdiv : (∏ v ∈ V, v.asIdeal) ∣ Ideal.span {(m : 𝓞 K)} := by
    refine Finset.prod_dvd_of_coprime (fun v _ w _ h => v.isCoprime_of_ne w h) ?_
    intro v h
    exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr
      ((index_reduces_to_zero v m).mp (hv v h)))
  have hnorm := map_dvd Ideal.absNorm hdiv
  rw [map_prod, Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank] at hnorm
  have hle : (∏ v ∈ V, (v.asIdeal.absNorm : ℝ)) ≤
      (m : ℝ) ^ Module.finrank ℚ K := by
    exact_mod_cast Nat.le_of_dvd (pow_pos hm _) hnorm
  have hpos (v : FinPlace K) : 0 < (v.asIdeal.absNorm : ℝ) := by
    rw [← v.step_pow_deg]
    exact pow_pos (lt_trans zero_lt_one v.one_lt_step) _
  have hlog := Real.log_le_log (prod_pos (fun v _ => hpos v)) hle
  rw [Real.log_prod (fun v _ => (hpos v).ne'), Real.log_pow, mul_comm] at hlog
  unfold primeWeight
  rw [← sum_div]
  exact (div_le_iff₀ (by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)) :
    (0 : ℝ) < Module.finrank ℚ K)).mpr hlog

theorem index_weight_outside (T : Finset (FinPlace K)) (m : ℕ) (hm : 0 < m) :
    ∑ v ∈ indexPlaces T m hm, primeWeight v ≤ Real.log m := by
  apply index_weight m hm
  intro v hv
  apply lt_of_le_of_ne _ ((mem_indexPlaces T m hm v).mp hv).1
  exact (v.abv_le_one_iff _).mp
    (v.isNonarchimedean.apply_natCast_le_one (map_zero_le v.abv 1) (map_one v.abv))

end Q474.Counter
