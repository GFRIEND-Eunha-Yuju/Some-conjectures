import Mathlib

/-!
# The denominator test in §4

The input supplies a fixed nonzero denominator and a deterministic finite orbit
whose state determines the numerator modulo that denominator. In the matrix
application the state is the vector reduced modulo the common denominator.
The transition need not be invertible. The last theorem gives a search window
starting at any prescribed threshold, for example an eventual sign cutoff.
-/

namespace Q472.Mixed.Denominator

theorem integral_iff_dvd {x : ℚ} {a D : ℤ} (hD : D ≠ 0)
    (ha : x * (D : ℚ) = (a : ℚ)) :
    (∃ z : ℤ, (z : ℚ) = x) ↔ D ∣ a := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have h : (a : ℚ) = (D : ℚ) * (z : ℚ) := by
      rw [hz, mul_comm, ha]
    exact_mod_cast h
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    apply mul_right_cancel₀ (show (D : ℚ) ≠ 0 by exact_mod_cast hD)
    rw [ha, hz, Int.cast_mul, mul_comm]

variable {S : Type*} [Fintype S]

/-- The first repeated state occurs by time `Fintype.card S`. -/
theorem state_period (state : ℕ → S) (step : S → S)
    (hstep : ∀ n, state (n + 1) = step (state n)) :
    ∃ b p : ℕ, 0 < p ∧ b + p ≤ Fintype.card S ∧
      ∀ n ≥ b, state (n + p) = state n := by
  have repeat_pair : ∃ i j : ℕ, i < j ∧ j ≤ Fintype.card S ∧ state i = state j := by
    by_contra h
    have hinj : Function.Injective
        (fun i : Fin (Fintype.card S + 1) => state i.val) := by
      intro i j hij
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · exact False.elim (h ⟨i.val, j.val, hlt, Nat.le_of_lt_succ j.isLt, hij⟩)
      · exact Fin.ext heq
      · exact False.elim (h ⟨j.val, i.val, hgt, Nat.le_of_lt_succ i.isLt, hij.symm⟩)
    have hcard := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_fin] at hcard
    omega
  obtain ⟨i, j, hij, hj, hsame⟩ := repeat_pair
  refine ⟨i, j - i, by omega, by omega, ?_⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [show i + (j - i) = j by omega]
    exact hsame.symm
  | succ k _ ih =>
    rw [show k + 1 + (j - i) = k + (j - i) + 1 by omega, hstep, hstep, ih]

theorem eventually_integral_periodic (state : ℕ → S) (step : S → S)
    (hstep : ∀ n, state (n + 1) = step (state n))
    (x : ℕ → ℚ) (num : ℕ → ℤ) (D : ℤ) (hD : D ≠ 0)
    (hnum : ∀ n, x n * (D : ℚ) = (num n : ℚ))
    (hmod : ∀ i j, state i = state j → D ∣ num i - num j) :
    ∃ b p : ℕ, 0 < p ∧ b + p ≤ Fintype.card S ∧
      ∀ n ≥ b, ((∃ z : ℤ, (z : ℚ) = x (n + p)) ↔ ∃ z : ℤ, (z : ℚ) = x n) := by
  obtain ⟨b, p, hp, hb, hperiod⟩ := state_period state step hstep
  refine ⟨b, p, hp, hb, ?_⟩
  intro n hn
  rw [integral_iff_dvd hD (hnum (n + p)), integral_iff_dvd hD (hnum n)]
  constructor
  · intro h
    have hd := hmod n (n + p) (hperiod n hn).symm
    simpa only [sub_add_cancel] using dvd_add hd h
  · intro h
    have hd := hmod (n + p) n (hperiod n hn)
    simpa only [sub_add_cancel] using dvd_add hd h

/-- The finite test uses only divisibility of integers and has no period input. -/
theorem integral_tail_iff_window (state : ℕ → S) (step : S → S)
    (hstep : ∀ n, state (n + 1) = step (state n))
    (x : ℕ → ℚ) (num : ℕ → ℤ) (D : ℤ) (hD : D ≠ 0)
    (hnum : ∀ n, x n * (D : ℚ) = (num n : ℚ))
    (hmod : ∀ i j, state i = state j → D ∣ num i - num j) (cut : ℕ) :
    (∃ n ≥ cut, ∃ z : ℤ, (z : ℚ) = x n) ↔
      ∃ i : Fin (Fintype.card S), D ∣ num (cut + i.val) := by
  constructor
  · obtain ⟨b, p, hp, hb, hperiod⟩ :=
      eventually_integral_periodic state step hstep x num D hD hnum hmod
    rintro ⟨n, hn, hx⟩
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hsmall : n < cut + Fintype.card S
      · refine ⟨⟨n - cut, by omega⟩, ?_⟩
        change D ∣ num (cut + (n - cut))
        rw [show cut + (n - cut) = n by omega]
        exact (integral_iff_dvd hD (hnum n)).mp hx
      · apply ih (n - p) (by omega) (by omega)
        apply (hperiod (n - p) (by omega)).mp
        rw [show n - p + p = n by omega]
        exact hx
  · rintro ⟨i, hi⟩
    exact ⟨cut + i.val, by omega, (integral_iff_dvd hD (hnum _)).mpr hi⟩

end Q472.Mixed.Denominator
