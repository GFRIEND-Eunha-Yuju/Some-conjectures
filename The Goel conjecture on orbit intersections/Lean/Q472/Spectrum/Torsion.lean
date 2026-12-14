import Mathlib

/-!
Section 3. A common progression step that removes all torsion ratios
between eigenvalues in a number field. A degree bound suffices as input.
The power comparison includes zero eigenvalues.
-/

namespace Q472.Spectrum.Torsion

/-- Every prime power dividing the order is at most twice its totient,
and the latter divides the totient of the order. -/
theorem dvd_factorial_of_totient_le {d D : ℕ} (hd : 0 < d) (hD : d.totient ≤ D) :
    d ∣ (2 * D).factorial := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hk
  cases k with
  | zero => simp
  | succ k =>
    have ht : (p ^ (k + 1)).totient ≤ D :=
      (Nat.le_of_dvd (Nat.totient_pos.mpr hd) (Nat.totient_dvd_of_dvd hk)).trans hD
    rw [Nat.totient_prime_pow_succ hp] at ht
    have hp' : p ≤ 2 * (p - 1) := by
      have := hp.two_le
      omega
    apply Nat.dvd_factorial (pow_pos hp.pos _)
    calc
      p ^ (k + 1) = p ^ k * p := pow_succ _ _
      _ ≤ p ^ k * (2 * (p - 1)) := Nat.mul_le_mul_left _ hp'
      _ = 2 * (p ^ k * (p - 1)) := by ac_rfl
      _ ≤ 2 * D := Nat.mul_le_mul_left _ ht

/-- The field degree bounds Euler's totient of the order by cyclotomic
irreducibility over the rationals. -/
theorem order_dvd_factorial (K : Type*) [Field K] [NumberField K]
    (x : K) (n : ℕ) (hn : 0 < n) (hx : x ^ n = 1) :
    orderOf x ∣ (2 * Module.finrank ℚ K).factorial := by
  have hd : 0 < orderOf x :=
    Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one hx) hn
  have hroot : IsPrimitiveRoot x (orderOf x) := IsPrimitiveRoot.iff_orderOf.mpr rfl
  apply dvd_factorial_of_totient_le hd
  have hirr : Irreducible (Polynomial.cyclotomic (Nat.lcm (orderOf x) (orderOf x)) ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (by simpa only [Nat.lcm_self] using hd)
  simpa only [Nat.lcm_self] using hroot.lcm_totient_le_finrank (K := ℚ) hroot hirr

/-- Any multiple of the displayed factorial works, so a progression
can be further subdivided without reintroducing distinct torsion ratios. -/
theorem power_eq_of_dvd (K : Type*) [Field K] [NumberField K] (M : ℕ)
    (hM : (2 * Module.finrank ℚ K).factorial ∣ M) (a b : K) (n : ℕ)
    (hn : 0 < n) (he : (a ^ M) ^ n = (b ^ M) ^ n) :
    a ^ M = b ^ M := by
  by_cases hzero : M = 0
  · simp [hzero]
  by_cases hb : b = 0
  · rw [hb, zero_pow hzero, zero_pow hn.ne'] at he
    rw [hb, zero_pow hzero]
    by_contra hne
    exact pow_ne_zero n hne he
  have hratio : (a / b) ^ (M * n) = 1 := by
    rw [pow_mul, div_pow, div_pow, he, div_self (pow_ne_zero n (pow_ne_zero M hb))]
  have hdiv : orderOf (a / b) ∣ M :=
    (order_dvd_factorial K (a / b) (M * n)
      (Nat.mul_pos (Nat.pos_of_ne_zero hzero) hn) hratio).trans hM
  have hpow : (a / b) ^ M = 1 := orderOf_dvd_iff_pow_eq_one.mp hdiv
  rw [div_pow] at hpow
  simpa only [one_mul] using (div_eq_iff (pow_ne_zero M hb)).mp hpow

theorem exists_power (K : Type*) [Field K] [NumberField K] :
    ∃ M : ℕ, 0 < M ∧ ∀ (a b : K) (n : ℕ), 0 < n →
      (a ^ M) ^ n = (b ^ M) ^ n → a ^ M = b ^ M := by
  exact ⟨(2 * Module.finrank ℚ K).factorial, Nat.factorial_pos _,
    power_eq_of_dvd K _ (dvd_refl _)⟩

end Q472.Spectrum.Torsion
