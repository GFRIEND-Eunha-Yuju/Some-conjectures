import Mathlib

/-! Integral representatives without division in the ring of integers. -/

namespace Q476.Growth

open NumberField

variable {K J : Type*} [Field K] [NumberField K]

section
variable [Fintype J] [DecidableEq J]

/-- Multiply each numerator by every denominator except its own. -/
def clearCoordinates (den : J → ℕ) (num : J → 𝓞 K) (i : J) : 𝓞 K :=
  ((∏ j ∈ Finset.univ.erase i, den j : ℕ) : 𝓞 K) * num i

theorem clearCoordinates_scale (x : J → K) (den : J → ℕ) (num : J → 𝓞 K)
    (fraction : ∀ i, (den i : K) * x i = (num i : K)) :
    (fun i => (clearCoordinates den num i : K)) = ((∏ j, den j : ℕ) : K) • x := by
  funext i
  have prod : (∏ j ∈ Finset.univ.erase i, den j) * den i = ∏ j, den j :=
    Finset.prod_erase_mul _ den (Finset.mem_univ i)
  rw [Pi.smul_apply, smul_eq_mul, clearCoordinates, RingOfIntegers.coe_eq_algebraMap,
    map_mul, map_natCast, ← RingOfIntegers.coe_eq_algebraMap, ← fraction i,
    ← mul_assoc, ← Nat.cast_mul, prod]

theorem clearCoordinates_nonzero {x : J → K} (hx : x ≠ 0) {den : J → ℕ} {num : J → 𝓞 K}
    (positive : ∀ i, den i ≠ 0) (fraction : ∀ i, (den i : K) * x i = (num i : K)) :
    clearCoordinates den num ≠ 0 := by
  have nz : (∏ i, den i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => positive i
  have scale := clearCoordinates_scale x den num fraction
  intro zero
  apply smul_ne_zero (show ((∏ i, den i : ℕ) : K) ≠ 0 by exact_mod_cast nz) hx
  rw [← scale, zero]
  funext i
  exact map_zero (algebraMap (𝓞 K) K)

end

theorem integral_coordinates [Finite J] (x : J → K) (hx : x ≠ 0) :
    ∃ y : J → 𝓞 K, y ≠ 0 ∧ ∃ c : K, c ≠ 0 ∧ (fun j => (y j : K)) = c • x := by
  classical
  letI := Fintype.ofFinite J
  have fractions : ∀ i : J, ∃ n : ℕ, ∃ a : 𝓞 K, n ≠ 0 ∧ (n : K) * x i = (a : K) := by
    intro i
    obtain ⟨n, hn, a, ha, _⟩ :=
      NumberField.exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow (x i)
    exact ⟨n, a, hn, ha⟩
  choose den num spec using fractions
  have positive : ∀ i, den i ≠ 0 := fun i => (spec i).1
  have fraction : ∀ i, (den i : K) * x i = (num i : K) := fun i => (spec i).2
  have nz : (∏ i, den i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => positive i
  exact ⟨clearCoordinates den num, clearCoordinates_nonzero hx positive fraction,
    ((∏ i, den i : ℕ) : K), by exact_mod_cast nz, clearCoordinates_scale x den num fraction⟩

end Q476.Growth
