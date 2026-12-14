import Q474.Counter.OrbitFactor
import Q474.Counter.ConcreteOrder
import Q474.Counter.Variable

/-! Section 7: assembling the orbit, factorization, evaluation and finite-place steps. -/

namespace Q474.Counter

open IsDedekindDomain
open scoped BigOperators

variable {K A R : Type*} [Field K] [CharZero K] [AddCommGroup A]
  [NoZeroDivisors (AddMonoidAlgebra K A)] [CommRing R] [IsDedekindDomain R]
  [Algebra R K] [IsFractionRing R K]

/-- An orbit with at least two elements produces a simple prime at every
index at which the geometric factors have the isolated places of Section 4. -/
theorem hasSimplePrime_of_orbit (G : Type*) [Group G] [Fintype G]
    [DistribMulAction G A] {κ ι : Type*} [Fintype κ] [Fintype ι]
    (coord : κ → A →+ ℤ) (F : AddMonoidAlgebra K A)
    (sep : ∀ x ∈ F.coeff.support, ∀ y ∈ F.coeff.support, x ≠ y → ∃ i, coord i x ≠ coord i y)
    (trans : ∀ x ∈ F.coeff.support, ∀ y ∈ F.coeff.support, ∃ g : G, g • x = y)
    (hcard : 1 < F.coeff.support.card)
    {c : AddMonoidAlgebra K A} (hc : IsUnit c)
    (f : ι → AddMonoidAlgebra K A) (e : ι → ℕ) (hF : F = c * ∏ i, f i ^ e i)
    (ev : AddMonoidAlgebra K A →+* K) {z : ℤ} (hz : ev F = (z : K))
    (hf : ∀ i, ev (f i) ≠ 0)
    (hplaces : ∀ i, ∃ v : HeightOneSpectrum R,
      (placeOrder v K).ord (ev c) = 0 ∧ (placeOrder v K).ord (ev (f i)) = 1 ∧
      ∀ j, j ≠ i → (placeOrder v K).ord (ev (f j)) = 0) :
    HasSimplePrime z := by
  obtain ⟨i, hi⟩ := orbit_factor_exponent_one G coord F sep trans hcard hc f e hF
  obtain ⟨v, hvc, hvi, hvj⟩ := hplaces i
  apply exists_prime_dvd_once_of_isolated v (hc.map ev).ne_zero hvc
    (fun j => ev (f j)) e hf i hi hvi hvj
  simpa only [hF, map_mul, map_prod, map_pow] using hz

end Q474.Counter
