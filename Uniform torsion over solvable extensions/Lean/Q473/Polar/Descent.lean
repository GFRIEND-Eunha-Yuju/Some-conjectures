import Mathlib

namespace Q473.Polar

/-- A shortest moved vector has displacement three times a strictly shorter
vector. Thus that displacement is itself fixed, contradicting positivity. -/
theorem level_three_rigidity {G : Type*} [AddCommGroup G] (q : G → ℕ)
    (hzero : ∀ x, q x = 0 ↔ x = 0)
    (hpar : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (U : G →+ G) (hU : ∀ x, q (U x) = q x)
    (hlevel : ∀ x, ∃ y, U x - x = (3 : ℕ) • y) (x : G) : U x = x := by
  have hthree (y : G) : q ((3 : ℕ) • y) = 9 * q y := by
    have h₂ := hpar y y
    rw [sub_self, (hzero 0).mpr rfl] at h₂
    have h₃ := hpar (y + y) y
    rw [add_sub_cancel_right] at h₃
    rw [show (3 : ℕ) • y = y + y + y by
      rw [show (3 : ℕ) = 2 + 1 by rfl, add_smul, one_smul, two_smul]]
    omega
  suffices ∀ n : ℕ, ∀ t : G, q t = n → U t = t from this (q x) x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t hn
    by_cases ht : q t = 0
    · rw [(hzero _).mp ht, map_zero]
    obtain ⟨y, hy⟩ := hlevel t
    have hylt : q y < n := by
      have h := hpar (U t) t
      rw [hy, hthree, hU] at h
      omega
    have hfix : U (U t - t) = U t - t := by
      rw [hy, map_nsmul, ih (q y) hylt y rfl]
    have hplus : U t + (U t - t) = U (U t) := by
      rw [← hfix, ← map_add]
      congr 1
      abel
    have hminus : U t - (U t - t) = t := by abel
    have h := hpar (U t) (U t - t)
    rw [hplus, hminus, hU, hU] at h
    exact sub_eq_zero.mp ((hzero _).mp (by omega))

end Q473.Polar
