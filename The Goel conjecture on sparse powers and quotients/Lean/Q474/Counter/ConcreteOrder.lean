import Mathlib.RingTheory.DedekindDomain.SInteger
import Q474.Arithmetic.Orders
import Q474.Counter.Valuation

/-! Apply the isolated-factor computation to a normalized finite place. -/

namespace Q474.Counter

open IsDedekindDomain Q474.Arithmetic
open scoped BigOperators

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- The finite order at a prime ideal. At zero the function has value zero
by the convention for `WithZero.log`. Multiplicativity only uses nonzero inputs. -/
noncomputable def placeOrder (v : HeightOneSpectrum R) (K : Type*) [Field K]
    [Algebra R K] [IsFractionRing R K] : FiniteOrder K where
  ord x := -WithZero.log (v.valuation K x)
  mul := by
    intro x y hx hy
    rw [map_mul, WithZero.log_mul ((v.valuation K).ne_zero_iff.mpr hx)
      ((v.valuation K).ne_zero_iff.mpr hy), neg_add]

variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem placeOrder_nonneg_iff (v : HeightOneSpectrum R) {x : K} :
    0 ≤ (placeOrder v K).ord x ↔ v.valuation K x ≤ 1 := by
  change 0 ≤ -WithZero.log (v.valuation K x) ↔ _
  by_cases hx : v.valuation K x = 0
  · simp [hx]
  rw [neg_nonneg, WithZero.log_le_iff_le_exp hx, WithZero.exp_zero]

theorem placeOrder_nonneg_of_integral (v : HeightOneSpectrum R) {x : K}
    (hx : v.valuation K x ≤ 1) : 0 ≤ (placeOrder v K).ord x :=
  (placeOrder_nonneg_iff v).mpr hx

theorem placeOrder_nonneg_of_mem_integer {S : Set (HeightOneSpectrum R)} {x : K}
    (hx : x ∈ S.integer K) (v : HeightOneSpectrum R) (hv : v ∉ S) :
    0 ≤ (placeOrder v K).ord x := by
  change ∀ w : HeightOneSpectrum R, w ∉ S → w.valuation K x ≤ 1 at hx
  exact placeOrder_nonneg_of_integral v (hx v hv)

theorem placeOrder_eq_one_iff (v : HeightOneSpectrum R) {x : K} :
    (placeOrder v K).ord x = 1 ↔ v.valuation K x = WithZero.exp (-1 : ℤ) := by
  change -WithZero.log (v.valuation K x) = 1 ↔ _
  constructor
  · intro h
    have hne : v.valuation K x ≠ 0 := by
      intro hx
      simp [hx] at h
    have hlog : WithZero.log (v.valuation K x) = (-1 : ℤ) := by omega
    rw [← hlog, WithZero.exp_log hne]
  · intro h
    rw [h, WithZero.log_exp, neg_neg]

theorem exists_prime_dvd_once_of_placeOrder (v : HeightOneSpectrum R) {z : ℤ}
    (h : (placeOrder v K).ord (z : K) = 1) :
    ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ z ∧ ¬ (p : ℤ) ^ 2 ∣ z :=
  exists_prime_dvd_once_of_valuation v ((placeOrder_eq_one_iff v).mp h)

/-- A simple isolated factor forces one rational prime to divide the
integer value exactly once, irrespective of the other multiplicities. -/
theorem exists_prime_dvd_once_of_isolated {ι : Type*} [Fintype ι]
    (v : HeightOneSpectrum R) {z : ℤ} {c : K} (hc : c ≠ 0)
    (hvc : (placeOrder v K).ord c = 0) (f : ι → K) (e : ι → ℕ)
    (hf : ∀ i, f i ≠ 0) (i : ι) (he : e i = 1)
    (hi : (placeOrder v K).ord (f i) = 1)
    (hrest : ∀ j, j ≠ i → (placeOrder v K).ord (f j) = 0)
    (hz : c * ∏ j, f j ^ e j = (z : K)) :
    ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ z ∧ ¬ (p : ℤ) ^ 2 ∣ z := by
  have h := (placeOrder v K).at_isolated hc hvc f e hf i hi hrest
  rw [hz, he, Nat.cast_one] at h
  exact exists_prime_dvd_once_of_placeOrder v h

end Q474.Counter
