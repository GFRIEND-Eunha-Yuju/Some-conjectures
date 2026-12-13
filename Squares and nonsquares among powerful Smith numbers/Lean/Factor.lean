import Digits

namespace Smith

/-- The sum of the decimal digit sums of prime factors, counted with multiplicity. -/
def F (n : ℕ) := (n.primeFactorsList.map S).sum

theorem F_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : F (a*b) = F a + F b := by
  simpa [F] using ((Nat.perm_primeFactorsList_mul ha.ne' hb.ne').map S).sum_eq

theorem F_pow {a : ℕ} (ha : 0 < a) (k : ℕ) : F (a^k) = k*F a := by
  induction k with
  | zero => simp [F]
  | succ k ih => rw [pow_succ, F_mul (pow_pos ha k) ha, ih, Nat.succ_mul]

theorem F_prime {p : ℕ} (hp : p.Prime) : F p = S p := by
  simp [F, Nat.primeFactorsList_prime hp]

private theorem S_digit {d : ℕ} (hd : d < 10) : S d = d := by
  by_cases hz : d = 0
  · simp [hz, S]
  simp [S, Nat.digits_of_lt 10 d hz hd]

theorem F_ten : F 10 = 7 := by
  rw [show (10 : ℕ) = 2*5 from rfl, F_mul (a := 2) (b := 5) (by decide) (by decide),
    F_prime (p := 2) (by decide), F_prime (p := 5) (by decide), S_digit (d := 2) (by decide), S_digit (d := 5) (by decide)]

private theorem prefix_bound {q : ℕ} (hq : 9 ≤ q) : (q+1)^9 ≤ 10*q^9 := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (9 : ℕ)^9 by decide)
  calc
    9^9 * (q+1)^9 = (9*(q+1))^9 := (mul_pow ..).symm
    _ ≤ (10*q)^9 := Nat.pow_le_pow_left (by omega) 9
    _ = 10^9*q^9 := mul_pow ..
    _ ≤ (9^9*10)*q^9 := Nat.mul_le_mul_right _ (by decide)
    _ = 9^9*(10*q^9) := mul_assoc ..

/-- The only possible exceptions to the digit bound have every digit equal to nine.
It suffices to remember their divisibility by nine. -/
private theorem digit_bound (n : ℕ) (hn : 2 ≤ n) :
    10^(S n) ≤ n^9 ∨ (9 ∣ n ∧ 10^(S n) ≤ (n+1)^9) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases small : n < 10
    · rw [S_digit small]
      interval_cases n <;> decide
    let q := n / 10
    let r := n % 10
    have hr : r < 10 := by unfold r; omega
    have eq : n = q*10 + r := by unfold q r; omega
    have dig : S n = S q + r := by
      conv => lhs; rw [eq]
      exact (S_append (a := q) (b := r) (k := 1) hr).trans (by rw [S_digit hr])
    rw [dig, pow_add]
    have er : 10^r ≤ (10 : ℕ)^9 := Nat.pow_le_pow_right (by decide) (by omega)
    by_cases hq : q = 1
    · left
      rw [hq, S_digit (d := 1) (by decide)]
      by_cases he : r = 9
      · rw [he]
        exact (show 10^1 * (10:ℕ)^9 ≤ 19^9 by decide).trans
          (Nat.pow_le_pow_left (by omega) _)
      calc
        10^1 * 10^r ≤ 10^1 * (10:ℕ)^8 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
        _ = (10:ℕ)^9 := by decide
        _ ≤ n^9 := Nat.pow_le_pow_left (by omega) _
    rcases ih q (by unfold q; omega) (by unfold q; omega) with good | ⟨bad, est⟩
    · left
      calc
        10^S q * 10^r ≤ q^9*10^9 := Nat.mul_le_mul good er
        _ = (q*10)^9 := (mul_pow ..).symm
        _ ≤ n^9 := Nat.pow_le_pow_left (by omega) _
    by_cases he : r = 9
    · right
      refine ⟨by omega, ?_⟩
      calc
        10^S q * 10^r ≤ (q+1)^9*10^9 := Nat.mul_le_mul est er
        _ = ((q+1)*10)^9 := (mul_pow ..).symm
        _ = (n+1)^9 := by rw [show (q+1)*10 = n+1 by omega]
    left
    calc
      10^S q * 10^r ≤ (10*q^9)*10^8 := Nat.mul_le_mul
        (est.trans (prefix_bound (by unfold q at *; omega)))
        (Nat.pow_le_pow_right (by decide) (by omega))
      _ = (q*10)^9 := by rw [mul_pow]; ring
      _ ≤ n^9 := Nat.pow_le_pow_left (by omega) _

private theorem list_bound (l : List ℕ) (hl : ∀ p ∈ l, Nat.Prime p) :
    10^((l.map S).sum) ≤ l.prod^9 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := hl p (by simp)
    have step : 10^S p ≤ p^9 := by
      rcases digit_bound p hp.two_le with h | ⟨h, _⟩
      · exact h
      rcases (Nat.dvd_prime hp).mp h with impossible | eq
      · contradiction
      · subst p; exact absurd hp (by decide)
    rw [List.map_cons, List.sum_cons, List.prod_cons, pow_add, mul_pow]
    exact Nat.mul_le_mul step (ih (fun p h ↦ hl p (by simp [h])))

theorem F_bound {a k : ℕ} (ha : 0 < a) (h : a < 10^k) : F a ≤ 9*k := by
  have est := list_bound a.primeFactorsList (fun _ hp ↦ Nat.prime_of_mem_primeFactorsList hp)
  rw [Nat.prod_primeFactorsList ha.ne'] at est
  have bound := est.trans (Nat.pow_le_pow_left h.le 9)
  rw [← pow_mul, Nat.mul_comm k 9] at bound
  exact (pow_le_pow_iff_right₀ (by decide : (1 : ℕ) < 10)).mp bound

end Smith
