import Digits

namespace Smith

private theorem distribute_pow {p : ℤ} (hp : Prime p) (L : ℕ) (a b : ℤ)
    (hd : p^L ∣ a*b) :
    ∃ i j : ℕ, L = i+j ∧ p^i ∣ a ∧ p^j ∣ b := by
  induction L generalizing a b with
  | zero => exact ⟨0, 0, rfl, by simp, by simp⟩
  | succ L ih =>
    rw [pow_succ'] at hd
    rcases hp.dvd_or_dvd ((dvd_mul_right p (p^L)).trans hd) with ha | hb
    · obtain ⟨u,rfl⟩ := ha
      rw [mul_assoc, mul_dvd_mul_iff_left hp.ne_zero] at hd
      obtain ⟨i,j,hij,hi,hj⟩ := ih u b hd
      exact ⟨i+1,j,by omega,by rw [pow_succ']; exact mul_dvd_mul dvd_rfl hi,hj⟩
    · obtain ⟨u,rfl⟩ := hb
      rw [mul_left_comm a p u, mul_dvd_mul_iff_left hp.ne_zero] at hd
      obtain ⟨i,j,hij,hi,hj⟩ := ih a u hd
      exact ⟨i,j+1,by omega,hi,by rw [pow_succ']; exact mul_dvd_mul dvd_rfl hj⟩

private theorem low_sign {p : ℤ} (hp : Prime p) (L R : ℕ) (c m n : ℤ)
    (hm : ¬ p^R ∣ m) (hd : p^L ∣ c*((n-m)*(m+n))) :
    p^L ∣ 2*c*p^R*n - 2*c*p^R*m ∨ p^L ∣ 2*c*p^R*m + 2*c*p^R*n := by
  obtain ⟨a,b,hab,ha,hb⟩ := distribute_pow hp L _ _ hd
  obtain ⟨i,j,hij,hi,hj⟩ := distribute_pow hp b _ _ hb
  have hsmall : p^(min i j) ∣ 2*p^R := by
    have h2 : p^(min i j) ∣ 2*m := by
      rw [show 2*m = (m+n)-(n-m) by ring]
      exact dvd_sub ((pow_dvd_pow p (min_le_right i j)).trans hj)
        ((pow_dvd_pow p (min_le_left i j)).trans hi)
    obtain ⟨u,v,huv,hu,hv⟩ := distribute_pow hp _ _ _ h2
    have hvR : v ≤ R := le_of_not_ge fun h => hm ((pow_dvd_pow p h).trans hv)
    rw [huv, pow_add]
    exact mul_dvd_mul hu (pow_dvd_pow p hvR)
  rw [hab,hij,pow_add,pow_add]
  rcases le_total i j with h | h
  · rw [min_eq_left h] at hsmall
    right
    rw [show 2*c*p^R*m + 2*c*p^R*n = c*((2*p^R)*(m+n)) by ring]
    exact mul_dvd_mul ha (mul_dvd_mul hsmall hj)
  · rw [min_eq_right h] at hsmall
    left
    rw [show 2*c*p^R*n - 2*c*p^R*m = c*((n-m)*(2*p^R)) by ring]
    exact mul_dvd_mul ha (mul_dvd_mul hi hsmall)

theorem low_prime (p L R c k m n : ℕ) (hp : p.Prime) (hp' : p.Coprime 101)
    (hm : ¬ p^R ∣ m) (heq : c * (101^k * m)^2 ≡ c * (101^k * n)^2 [MOD p^L]) :
    (2*c*p^R*m ≡ 2*c*p^R*n [MOD p^L]) ∨
    ((2*c*p^R*m + 2*c*p^R*n) ≡ 0 [MOD p^L]) := by
  have hcop : (p^L).Coprime ((101^k)^2) := ((hp'.pow_left L).pow_right k).pow_right 2
  have he : c*m^2 ≡ c*n^2 [MOD p^L] := by
    apply Nat.ModEq.cancel_left_of_coprime hcop
    simpa only [mul_pow, mul_left_comm c ((101^k)^2)] using heq
  have hd := Nat.modEq_iff_dvd.mp he
  push_cast at hd
  rw [Nat.modEq_iff_dvd, Nat.modEq_zero_iff_dvd, ← Int.natCast_dvd_natCast]
  push_cast
  apply low_sign (p := (p : ℤ)) (Nat.prime_iff_prime_int.mp hp) L R c m n (by exact_mod_cast hm)
  convert hd using 1
  ring

end Smith
