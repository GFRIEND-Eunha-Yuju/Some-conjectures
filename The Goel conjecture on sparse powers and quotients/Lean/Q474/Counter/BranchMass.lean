import Q474.Counter.OrbitCount
import Q474.Arithmetic.FromCounts

/-! Apply the pole-count inequalities with their actual height-one primes. -/

namespace Q474.Counter
open IsDedekindDomain

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K] {n : ℕ}

def massOfBranches (B : Arithmetic.BranchCounts R K n) {c : K}
    (hc : ∀ v ∈ B.V, (placeOrder v K).ord c = 0) : OrbitMass R c B.z where
  places := B.V
  weight := B.weight
  nonneg := B.hw
  integral := B.hint
  unit := hc
  remainder := B.remainder
  totalHeight := B.total
  height := B.height
  cost := B.cost
  losses := B.loss
  remainder_nonneg := B.hr
  part := B.hpart
  full := B.hfull
  global_bound := B.hglobal

theorem hasSimplePrime_of_branch_counts (B : Arithmetic.BranchCounts R K n)
    {c : K} (hc : c ≠ 0) (hunit : ∀ v ∈ B.V, (placeOrder v K).ord c = 0)
    (hz : ∀ j, B.z j ≠ 0) (e : Fin n → ℕ) (i : Fin n) (hi : e i = 1)
    {z : ℤ} (he : c * ∏ j, B.z j ^ e j = (z : K)) : HasSimplePrime z := by
  obtain ⟨v, hv, hvz, hvj⟩ := (massOfBranches B hunit).isolated i (B.hgap i)
  exact exists_prime_dvd_once_of_isolated v hc hv B.z e hz i hi hvz hvj he

theorem hasSimplePrime_of_one_branch (B : Arithmetic.BranchCounts R K 1)
    {z : ℤ} (he : B.z 0 = (z : K)) : HasSimplePrime z := by
  have hv1 (v : HeightOneSpectrum R) (_ : v ∈ B.V) : (placeOrder v K).ord 1 = 0 :=
    (placeOrder v K).at_one
  obtain ⟨v, _, hvz, _⟩ := (massOfBranches B hv1).isolated 0 (B.hgap 0)
  rw [he] at hvz
  exact exists_prime_dvd_once_of_placeOrder v hvz

end Q474.Counter
