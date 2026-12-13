import Mathlib

namespace Smith

/-- Sum of the decimal digits. -/
def S (n : ℕ) := (Nat.digits 10 n).sum

@[simp] theorem S_zero : S 0 = 0 := by simp [S]

theorem S_rec (n : ℕ) : S n = n % 10 + S (n / 10) := by
  rcases n with _ | n
  · simp
  · unfold S
    rw [Nat.digits_def' (by decide : 1 < 10) (Nat.succ_pos n), List.sum_cons]

theorem S_append {a b k : ℕ} (h : b < 10^k) : S (a*10^k+b) = S a + S b := by
  induction k generalizing b with
  | zero =>
    rw [pow_zero] at h
    have hb : b = 0 := by omega
    simp [hb]
  | succ k ih =>
    rw [pow_succ] at h ⊢
    rw [← mul_assoc, S_rec (a * 10 ^ k * 10 + b), S_rec b]
    have hmod : (a * 10 ^ k * 10 + b) % 10 = b % 10 := by omega
    have hdiv : (a * 10 ^ k * 10 + b) / 10 = a * 10 ^ k + b / 10 := by omega
    rw [hmod, hdiv, ih (b := b / 10) (by omega)]
    omega

theorem S_ten (a k : ℕ) : S (a*10^k) = S a := by
  simpa using S_append (a := a) (b := 0) (k := k) (by positivity)

theorem S_bound {a k : ℕ} (h : a < 10^k) : S a ≤ 9*k := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero] at h
    have ha : a = 0 := by omega
    simp [ha]
  | succ k ih =>
    rw [pow_succ] at h
    have := ih (a := a / 10) (by omega)
    rw [S_rec a]
    omega

end Smith
