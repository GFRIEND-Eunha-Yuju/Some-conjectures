import Q474.Concrete
import Q474.Counter.OrbitOrder

/-! The finite mass estimates of Section 4 imply the variable-prime conclusion
of Section 7. All places are the height-one primes of the specified ring. -/

namespace Q474.Counter

open IsDedekindDomain
open scoped BigOperators

variable {K ι : Type*} [Field K] [Fintype ι]

/-- Local and global bounds for one evaluated factorization. The height
gap is separate so that the cutoff estimate can be applied uniformly. -/
structure OrbitMass (R : Type*) [CommRing R] [IsDedekindDomain R]
    [Algebra R K] [IsFractionRing R K] (c : K) (f : ι → K) where
  places : Finset (HeightOneSpectrum R)
  weight : HeightOneSpectrum R → ℝ
  nonneg : ∀ v ∈ places, 0 ≤ weight v
  integral : ∀ v ∈ places, ∀ i, v.valuation K (f i) ≤ 1
  unit : ∀ v ∈ places, (placeOrder v K).ord c = 0
  remainder : ℝ
  totalHeight : ℝ
  height : ι → ℝ
  cost : ℝ
  losses : ℝ
  remainder_nonneg : 0 ≤ remainder
  part : ∀ i, height i ≤ (∑ v ∈ places,
    (((placeOrder v K).ord (f i)).toNat : ℝ) * weight v) + remainder
  full : (∑ v ∈ places, ((∑ i, ((placeOrder v K).ord (f i)).toNat : ℕ) : ℝ)
    * weight v) + remainder ≤ totalHeight + cost
  global_bound : totalHeight ≤ (∑ v ∈ places,
    if 0 < ∑ i, ((placeOrder v K).ord (f i)).toNat then weight v else 0) + losses

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]

theorem OrbitMass.isolated {c : K} {f : ι → K} (data : OrbitMass R c f)
    (i : ι) (gap : 2 * (data.losses + data.cost) < data.height i) :
    ∃ v : HeightOneSpectrum R, (placeOrder v K).ord c = 0 ∧
      (placeOrder v K).ord (f i) = 1 ∧ ∀ j, j ≠ i → (placeOrder v K).ord (f j) = 0 := by
  classical
  obtain ⟨v, hv, hi, hj⟩ := Q474.place_isolation data.places f data.weight i
    data.nonneg data.integral data.remainder data.totalHeight (data.height i) data.cost
    data.losses data.remainder_nonneg (data.part i) data.full data.global_bound gap
  exact ⟨v, data.unit v hv, hi, hj⟩

theorem hasSimplePrime_of_orbit_count [CharZero K] {A : Type*} [AddCommGroup A]
    [NoZeroDivisors (AddMonoidAlgebra K A)]
    (G : Type*) [Group G] [Fintype G] [DistribMulAction G A]
    {κ : Type*} [Fintype κ] (coord : κ → A →+ ℤ) (F : AddMonoidAlgebra K A)
    (sep : ∀ x ∈ F.coeff.support, ∀ y ∈ F.coeff.support, x ≠ y → ∃ i, coord i x ≠ coord i y)
    (trans : ∀ x ∈ F.coeff.support, ∀ y ∈ F.coeff.support, ∃ g : G, g • x = y)
    (hcard : 1 < F.coeff.support.card)
    {c : AddMonoidAlgebra K A} (hc : IsUnit c)
    (f : ι → AddMonoidAlgebra K A) (e : ι → ℕ) (hF : F = c * ∏ i, f i ^ e i)
    (ev : AddMonoidAlgebra K A →+* K) {z : ℤ} (hz : ev F = (z : K))
    (hf : ∀ i, ev (f i) ≠ 0)
    (data : OrbitMass R (ev c) (fun j => ev (f j)))
    (gap : ∀ i, 2 * (data.losses + data.cost) < data.height i) :
    HasSimplePrime z :=
  hasSimplePrime_of_orbit (R := R) G coord F sep trans hcard hc f e hF ev hz hf
    (fun i => data.isolated i (gap i))

/-- The real estimates needed to apply the common integer cutoff to every factor.
Only the two natural numbers b and c enter the algorithm. -/
def MeetsOrbitBounds {a : K} {f : ι → K} (D : OrbitMass R a f) (m b c : ℕ) : Prop :=
  ∀ i, ∃ slope tDegree radicalSlope logCoeff fixedCost scale : ℝ,
    0 < scale ∧ 1 ≤ scale * (slope - 2 * radicalSlope) ∧
    scale * (tDegree + 2 * logCoeff) ≤ b ∧
    scale * (2 * (fixedCost + D.cost)) ≤ c ∧
    slope * m - tDegree * Real.log m ≤ D.height i ∧
    D.losses ≤ radicalSlope * m + logCoeff * Real.log m + fixedCost

theorem MeetsOrbitBounds.gap {a : K} {f : ι → K} {D : OrbitMass R a f} {m b c : ℕ}
    (h : MeetsOrbitBounds D m b c) (hm : Q474.cutoff b c < m) :
    ∀ i, 2 * (D.losses + D.cost) < D.height i := by
  intro i
  obtain ⟨s, t, r, l, d, a', ha, hs, hb, hc, hl, hu⟩ := h i
  exact Q474.Counting.gap_after_cutoff b c m hm s t D.cost r l d a' (D.height i)
    D.losses ha hs hb hc hl hu

end Q474.Counter
