import Mathlib

/-!
# Separating the bases on arithmetic progressions

In §§3 and 6 the bases are nonzero field elements. They may include products
created by substitution. A degree bound for the field containing these bases
suffices to compute a common step without testing each quotient for torsion.
-/

namespace Q472.Univariate.Period

variable {ι K : Type*} [Field K]

def Clears (s : Finset ι) (a : ι → Kˣ) (d : ℕ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, IsOfFinOrder (a i / a j) → (a i / a j) ^ d = 1

theorem separated [DecidableEq K] (s : Finset ι) (a : ι → Kˣ) (d : ℕ)
    (hd : 0 < d) (hc : Clears s a d) {u v : Kˣ}
    (hu : u ∈ s.image (fun i => a i ^ d))
    (hv : v ∈ s.image (fun i => a i ^ d)) (hne : u ≠ v) :
    ¬ IsOfFinOrder (u / v) := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
  intro h
  rw [← div_pow] at h
  have hroot := hc i hi j hj ((isOfFinOrder_pow.mp h).resolve_right hd.ne')
  rw [div_pow] at hroot
  exact hne (div_eq_one.mp hroot)

theorem clears_factorial (s : Finset ι) (a : ι → Kˣ) (N : ℕ)
    (hN : ∀ i ∈ s, ∀ j ∈ s, IsOfFinOrder (a i / a j) → orderOf (a i / a j) ≤ N) :
    Clears s a (Nat.factorial N) := by
  intro i hi j hj h
  exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_factorial h.orderOf_pos (hN i hi j hj h))

/-- The positive integer D! times (D+1)!, computed from the degree bound alone. -/
def degreePeriod (D : ℕ) : ℕ :=
  Nat.factorial D * ∏ p ∈ Finset.Icc 1 (D + 1), p

theorem degreePeriod_pos (D : ℕ) : 0 < degreePeriod D := by
  unfold degreePeriod
  exact Nat.mul_pos (Nat.factorial_pos D) (Finset.prod_pos fun _ hp => (Finset.mem_Icc.mp hp).1)

/-- Euler's product formula gives m ∣ φ(m) ∏ p, over primes dividing m.
Each such prime satisfies p − 1 ∣ φ(m). -/
theorem dvd_degreePeriod_of_totient_le {m D : ℕ} (hm : 0 < m) (hD : m.totient ≤ D) :
    m ∣ degreePeriod D := by
  have ht : 0 < m.totient := Nat.totient_pos.mpr hm
  have hsub : m.primeFactors ⊆ Finset.Icc 1 (D + 1) := by
    intro p hp
    have hle := Nat.le_of_dvd ht (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp))
    rw [Nat.totient_prime (Nat.prime_of_mem_primeFactors hp)] at hle
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_primeFactors hp, by omega⟩
  have hdvd : m ∣ m.totient * ∏ p ∈ m.primeFactors, p := by
    rw [Nat.totient_mul_prod_primeFactors]
    exact dvd_mul_right _ _
  exact dvd_trans hdvd (mul_dvd_mul (Nat.dvd_factorial ht hD)
    (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hsub))

variable [NumberField K]

theorem pow_degreePeriod_eq_one (u : Kˣ) (D : ℕ) (hD : Module.finrank ℚ K ≤ D)
    (hu : IsOfFinOrder u) : u ^ degreePeriod D = 1 := by
  have hroot : IsPrimitiveRoot (u : K) (orderOf u) :=
    IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.orderOf u)
  have hirr : Irreducible (Polynomial.cyclotomic (Nat.lcm (orderOf u) (orderOf u)) ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (by simpa only [Nat.lcm_self] using hu.orderOf_pos)
  have hdeg : (orderOf u).totient ≤ Module.finrank ℚ K := by
    simpa only [Nat.lcm_self] using hroot.lcm_totient_le_finrank (K := ℚ) hroot hirr
  exact orderOf_dvd_iff_pow_eq_one.mp
    (dvd_degreePeriod_of_totient_le hu.orderOf_pos (hdeg.trans hD))

theorem clears_degreePeriod (s : Finset ι) (a : ι → Kˣ) (D : ℕ)
    (hD : Module.finrank ℚ K ≤ D) : Clears s a (degreePeriod D) := by
  intro i _ j _ h
  exact pow_degreePeriod_eq_one (a i / a j) D hD h

end Q472.Univariate.Period
