import Base

namespace Israel

theorem good_pow (j : ℕ) : Good (2^(2*j+1)) := by
  refine ⟨?_, 2, Or.inl rfl, ?_⟩
  · have h : (2:ℕ)^2 ≡ 1 [MOD 3] := by decide
    have he := (h.pow j).mul_right 2
    rw [← pow_mul, ← pow_succ, one_pow, one_mul] at he
    change 2^(2*j+1) % 3 = 2 % 3 at he
    omega
  · have h : len (2^(2*j+1)) ≤ j+1 := by
      apply (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr
      rw [pow_succ 2 (2*j), pow_mul, pow_succ 10 j]
      have h1 : ((2:ℕ)^2)^j ≤ 10^j := Nat.pow_le_pow_left (by decide) _
      have h2 : 0 < (10:ℕ)^j := by positivity
      omega
    exact pow_dvd_pow _ (by omega)

private theorem five_lower (k : ℕ) : 10^(k+2) ≤ (5:ℕ)^(2*k+3) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*k.succ+3 = 2*k+3+2 by omega, pow_add 5 (2*k+3) 2,
      show k.succ+2 = k+2+1 by omega, pow_succ 10 (k+2)]

    omega

theorem good_cases (n : ℕ) (hn : 0<n) (ht : ¬10 ∣ n) (hg : Good n) :
    1<n ∧ ((2 ∣ n ∧ ¬5 ∣ n) ∨ n=5) := by
  obtain ⟨hm,p,hp,hdiv⟩ := hg
  have hb : n < 10^len n := Nat.lt_base_pow_length_digits (by decide)
  have hd : 0 < len n := by
    by_contra! h
    rw [show len n = 0 by omega, pow_zero] at hb
    omega
  have hpd : p ∣ n := dvd_trans (dvd_pow_self p (by omega : 2*len n-1 ≠ 0)) hdiv
  refine ⟨by omega, ?_⟩
  rcases hp with rfl | rfl
  · left
    exact ⟨hpd, by omega⟩
  · right
    by_cases h : len n ≤ 1
    · rw [show len n = 1 by omega, pow_one] at hb
      omega
    have h1 := five_lower (len n-2)
    rw [show len n-2+2 = len n by omega,
      show 2*(len n-2)+3 = 2*len n-1 by omega] at h1
    exact False.elim ((not_le.mpr hb) (h1.trans (Nat.le_of_dvd hn hdiv)))

end Israel

