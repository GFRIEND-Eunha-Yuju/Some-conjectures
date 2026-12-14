import Q474.Counter.IndexWeight

/-! A positive rational integer can be used for all good-place tests.
It clears both numerators and denominators, so the test is independent
of the time variable and the ramification indices. -/

open OAI.NumberTheory.Transcendence.Arith Finset
open scoped NumberField Classical

namespace Q474.Counter

variable {K : Type} [Field K] [NumberField K]

theorem abv_eq_one_of_valuation (v : FinPlace K) {x : K} (hx : v.valuation K x = 1) :
    v.abv x = 1 := by
  have h : v.abv x = 1 ↔ v.valuation K x = 1 := by
    simpa using v.abv_eq_step_zpow_iff x 0
  exact h.mpr hx

theorem mem_indexPlaces_iff_dvd (T : Finset (FinPlace K)) (m : ℕ) (hm : 0 < m)
    (v : FinPlace K) :
    v ∈ indexPlaces T m hm ↔ v.resPrime.val ∣ m ∧ v ∉ T := by
  have hi : v.valuation K (m : K) ≤ 1 := (v.abv_le_one_iff _).mp
    (v.isNonarchimedean.apply_natCast_le_one (map_zero_le v.abv 1) (map_one v.abv))
  have he : v.valuation K (m : K) ≠ 1 ↔ v.valuation K (m : K) < 1 :=
    ⟨fun h => lt_of_le_of_ne hi h, fun h => h.ne⟩
  rw [mem_indexPlaces, he, index_reduces_to_zero, v.natCast_mem]

theorem bad_weight_dvd (T : Finset (FinPlace K)) (D : ℕ) (hd : 0 < D)
    (hT : ∀ v ∈ T, v.resPrime.val ∣ D) :
    ∑ v ∈ T, primeWeight v ≤ Real.log D := by
  apply index_weight D hd
  intro v hv
  rw [index_reduces_to_zero, v.natCast_mem]
  exact hT v hv

theorem bad_weight (T : Finset (FinPlace K)) :
    ∑ v ∈ T, primeWeight v ≤ Real.log (∏ v ∈ T, v.resPrime.val : ℕ) := by
  apply bad_weight_dvd
  · exact prod_pos (fun v _ => v.resPrime.property.pos)
  · exact fun v hv => dvd_prod_of_mem _ hv

theorem unit_of_denominator {x : K} (hx : x ≠ 0) (D : ℕ)
    (hd : IsIntegral ℤ ((D : K) * x)) (hi : IsIntegral ℤ ((D : K) * x⁻¹))
    (v : FinPlace K) (hv : v.valuation K (D : K) = 1) :
    v.abv x = 1 := by
  have h := (FinPlace.isIntegral_iff _).mp hd v
  have h' := (FinPlace.isIntegral_iff _).mp hi v
  rw [map_mul, abv_eq_one_of_valuation v hv, one_mul] at h h'
  rw [map_inv₀, inv_le_one_iff₀, or_iff_right (v.abv.pos hx).not_ge] at h'
  exact le_antisymm h h'

theorem finite_tests {ι : Type} [Finite ι] (x : ι → K) :
    ∃ D : ℕ, 0 < D ∧
      ∀ v : FinPlace K, v.valuation K (D : K) = 1 → ∀ i, x i ≠ 0 → v.abv (x i) = 1 := by
  let y := Sum.elim x (fun i => (x i)⁻¹)
  obtain ⟨D, hd, _, hi⟩ := Place.exists_denominator y (Set.finite_range y)
  exact ⟨D, hd, fun v hv i hx =>
    unit_of_denominator hx D (hi (.inl i)) (hi (.inr i)) v hv⟩

theorem monomial_units {ι : Type} [Nonempty ι] (g : ι → K) (a : ι → ℕ)
    (v : FinPlace K) (m : ℕ) (hm : v.valuation K (m : K) = 1)
    (hg : ∀ i, v.abv (g i) = 1) :
    (Place.fin v).abvMax (fun i => (m : K) ^ a i * (g i) ^ m) = 1 := by
  simp only [Place.abvMax, Place.abv_fin, map_mul, map_pow, hg,
    abv_eq_one_of_valuation v hm, one_pow, one_mul, ciSup_const]

end Q474.Counter
