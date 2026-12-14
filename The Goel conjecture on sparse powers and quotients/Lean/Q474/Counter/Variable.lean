import Q474.Counter.Descent
import Q474.Counter.Powers
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic

/-! Reassembling the variable-exponent calculation from its residue classes. -/

namespace Q474.Counter

/-- A prime appears to exact exponent one in an integer. -/
def HasSimplePrime (z : ℤ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ z ∧ ¬ (p : ℤ) ^ 2 ∣ z

theorem HasSimplePrime.not_power {z : ℤ} (h : HasSimplePrime z) : ¬ IsPerfectPower z := by
  obtain ⟨p, hp, h₁, h₂⟩ := h
  exact not_perfect_power_of_prime_dvd_once hp h₁ h₂

/-- `first r` is the first guaranteed good quotient on the class `r`. -/
def variableCutoff {w : ℕ} (first : Fin w → ℕ) : ℕ :=
  w * (Finset.univ.sup first)

theorem hasSimplePrime_after_cutoff (u : ℕ → ℤ) {w : ℕ} (hw : 0 < w)
    (first : Fin w → ℕ)
    (hclass : ∀ r : Fin w, ∀ m : ℕ, first r ≤ m → HasSimplePrime (u (w * m + r.val)))
    (n : ℕ) (hn : variableCutoff first ≤ n) : HasSimplePrime (u n) := by
  let r : Fin w := ⟨n % w, Nat.mod_lt n hw⟩
  have hle : first r ≤ n / w := by
    apply (Nat.le_div_iff_mul_le hw).mpr
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left w (Finset.le_sup (f := first)
      (Finset.mem_univ r))) hn
  have he : w * (n / w) + r.val = n := by
    rw [Nat.add_comm]
    exact Nat.mod_add_div n w
  have h := hclass r (n / w) hle
  rw [he] at h
  exact h

/-- Use the same bound for every exponent. The finite output is executable from
the sequence and the finite family of class bounds. -/
theorem variable_indices_exact (u : ℕ → ℤ) {w : ℕ} (hw : 0 < w)
    (first : Fin w → ℕ)
    (hclass : ∀ r : Fin w, ∀ m : ℕ, first r ≤ m → HasSimplePrime (u (w * m + r.val)))
    (n : ℕ) :
    n ∈ powerIndices u (variableCutoff first) ↔ IsPerfectPower (u n) := by
  exact mem_powerIndices_of_no_later u (variableCutoff first)
    (fun k hk => (hasSimplePrime_after_cutoff u hw first hclass k (Nat.le_of_lt hk)).not_power) n

end Q474.Counter
