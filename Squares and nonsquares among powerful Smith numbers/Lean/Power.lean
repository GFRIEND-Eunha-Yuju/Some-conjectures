import Mathlib

namespace Smith

def Powerful (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p^2 ∣ n

theorem square_powerful (m : ℕ) : Powerful (m^2) := by
  intro p hp h
  exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2

theorem other_powerful (m : ℕ) (hm : 0 < m) :
    Powerful (27*m^2) ∧ ¬ IsSquare (27*m^2) := by
  constructor
  · intro p hp h
    rcases hp.dvd_mul.mp h with h | h
    · have h3 : p ∣ 3 := hp.dvd_of_dvd_pow (n := 3) (show p ∣ (3:ℕ)^3 from h)
      have he := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp h3
      have : p = 3 := he.resolve_left hp.ne_one
      subst p
      exact dvd_mul_of_dvd_left (by decide : (3:ℕ)^2 ∣ 27) _
    · exact dvd_mul_of_dvd_right (square_powerful m p hp h) _
  · rintro ⟨k, hk⟩
    rw [← sq] at hk
    have h := congrArg (fun n : ℕ => n.factorization 3) hk
    have h27 : Nat.factorization 27 3 = 3 := by
      rw [show (27 : ℕ) = 3^3 by decide, Nat.factorization_pow,
        Finsupp.smul_apply, smul_eq_mul, (by decide : Nat.Prime 3).factorization_self]
    change (27*m^2).factorization 3 = (k^2).factorization 3 at h
    rw [Nat.factorization_mul (by decide) (pow_ne_zero 2 hm.ne'), Finsupp.add_apply, h27,
        Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul] at h
    omega

theorem both_composite (m : ℕ) (hm : 1 < m) :
    ¬ Nat.Prime (m^2) ∧ ¬ Nat.Prime (27*m^2) := by
  have h : m < m^2 := by nlinarith
  constructor
  · intro hp
    have hd : m ∣ m^2 := by rw [sq]; exact dvd_mul_right _ _
    exact (ne_of_lt h) (((Nat.dvd_prime hp).mp hd).resolve_left (ne_of_gt hm))
  · intro hp
    have hd : 27 ∣ 27*m^2 := dvd_mul_right _ _
    have := ((Nat.dvd_prime hp).mp hd).resolve_left (by decide)
    omega

end Smith
