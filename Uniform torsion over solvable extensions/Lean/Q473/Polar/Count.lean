import Mathlib

/-! The counting step of Q473, §3.3. The index is measured after multiplying
the intersection lattice by p. All comparisons of indices are exact. -/

namespace Q473.Polar

/-- Removing the homothety in rank 4i leaves a strictly positive prime power. -/
theorem residual_prime_power {p i index : ℕ} (hp : Nat.Prime p)
    (hpower : ∃ n : ℕ, index = p ^ n)
    (hlower : p ^ (4 * i + 2) ≤ index) :
    ∃ n : ℕ, index = p ^ (4 * i) * p ^ (n + 1) := by
  obtain ⟨n, rfl⟩ := hpower
  have hlt : 4 * i < n := by
    by_contra! hle
    have h₁ := Nat.pow_le_pow_right hp.pos hle
    have h₂ : p ^ (4 * i) < p ^ (4 * i + 2) :=
      pow_right_strictMono₀ hp.one_lt (by omega)
    exact (not_lt_of_ge (hlower.trans h₁)) h₂
  refine ⟨n - (4 * i + 1), ?_⟩
  rw [← pow_add, show 4 * i + (n - (4 * i + 1) + 1) = n by omega]

/-- Equal covolumes force the primes to be equal, even if the two image
groups have different exponents. -/
theorem prime_eq_of_equal_scaled_indices {p q i a b : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hap : ∃ n : ℕ, a = p ^ n) (hbq : ∃ n : ℕ, b = q ^ n)
    (ha : p ^ (4 * i + 2) ≤ a) (hb : q ^ (4 * i + 2) ≤ b)
    (heq : a * q ^ (4 * i) = b * p ^ (4 * i)) : p = q := by
  obtain ⟨m, rfl⟩ := residual_prime_power hp hap ha
  obtain ⟨n, rfl⟩ := residual_prime_power hq hbq hb
  have h : p ^ (m + 1) = q ^ (n + 1) := by
    apply Nat.mul_left_cancel (show 0 < p ^ (4 * i) * q ^ (4 * i) from
      Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _))
    calc
      _ = p ^ (4 * i) * p ^ (m + 1) * q ^ (4 * i) := by ac_rfl
      _ = q ^ (4 * i) * q ^ (n + 1) * p ^ (4 * i) := heq
      _ = _ := by ac_rfl
  have hd : p ∣ q ^ (n + 1) := by
    rw [← h, pow_succ]
    exact dvd_mul_left _ _
  exact (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd)

/-- The real volume of the reference lattice can be arbitrary and positive.
Only the volume-index identity, not the value of that volume, is needed. -/
theorem scaled_indices_of_volume {a b p q i : ℕ} {base volume : ℝ}
    (hbase : 0 < base)
    (ha : (a : ℝ) * base = (p : ℝ) ^ (4 * i) * volume)
    (hb : (b : ℝ) * base = (q : ℝ) ^ (4 * i) * volume) :
    a * q ^ (4 * i) = b * p ^ (4 * i) := by
  have h : (a : ℝ) * (q : ℝ) ^ (4 * i) = (b : ℝ) * (p : ℝ) ^ (4 * i) := by
    apply mul_right_cancel₀ hbase.ne'
    calc
      _ = (a : ℝ) * base * (q : ℝ) ^ (4 * i) := by ac_rfl
      _ = (b : ℝ) * base * (p : ℝ) ^ (4 * i) := by rw [ha, hb]; ac_rfl
      _ = _ := by ac_rfl
  exact_mod_cast h

/-- A single large gap would produce more distinct marked points than the
per-field bound. The comparison is required only for coincident points. -/
theorem no_excess_marked_points {Y : Type*} [Finite Y] {C i : ℕ}
    (hcard : Nat.card Y ≤ C) (p index : Fin (C + 1) → ℕ)
    (hp : ∀ j, Nat.Prime (p j)) (hinj : Function.Injective p)
    (hpower : ∀ j, ∃ n : ℕ, index j = p j ^ n)
    (hlower : ∀ j, p j ^ (4 * i + 2) ≤ index j)
    (point : Fin (C + 1) → Y)
    (hisom : ∀ j k, point j = point k →
      index j * p k ^ (4 * i) = index k * p j ^ (4 * i)) : False := by
  have h : Function.Injective point := by
    intro j k hjk
    exact hinj (prime_eq_of_equal_scaled_indices (hp j) (hp k) (hpower j)
      (hpower k) (hlower j) (hlower k) (hisom j k hjk))
  have hle := (Nat.card_le_card_of_injective point h).trans hcard
  simp at hle

end Q473.Polar
