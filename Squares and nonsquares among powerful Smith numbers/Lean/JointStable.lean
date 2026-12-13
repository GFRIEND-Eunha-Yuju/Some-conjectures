import Digits
namespace Smith
private theorem stable_digit {k c d n : ℕ} (hc : 0 < c)
    (hnd : ¬ c ∣ d) (hb : c*d < 10^k) (hn : 10^k ∣ (c*n+1)) :
    S (d*(n+1)) + S (d*n % 10^k) = S (d*n) + S (d*n % 10^k + d) := by
  have hr := Nat.mod_lt (d*n) (by positivity : 0 < (10:ℕ)^k)
  have hs : d*n % 10^k + d < 10^k := by
    by_contra! h
    let t := 10^k - d*n % 10^k
    have ht : t ≤ d := by unfold t; omega
    have ht' : d*n % 10^k + t = 10^k := by unfold t; omega
    have hdiv : 10^k ∣ d*n + t := by
      rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod, ht', Nat.mod_self]
    have e : c*t ≡ d [MOD 10^k] := by
      have h1 : c * (d*n+t) ≡ 0 [MOD 10^k] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hdiv c)
      have h2 : d * (c*n+1) ≡ 0 [MOD 10^k] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hn d)
      apply Nat.ModEq.add_left_cancel' (c*d*n)
      convert h1.trans h2.symm using 1 <;> ring
    have hct := lt_of_le_of_lt (Nat.mul_le_mul_left c ht) hb
    have hd' := lt_of_le_of_lt (Nat.le_mul_of_pos_left d hc) hb
    unfold Nat.ModEq at e
    rw [Nat.mod_eq_of_lt hct, Nat.mod_eq_of_lt hd'] at e
    exact hnd ⟨t, e.symm⟩
  have he : d*n / 10^k * 10^k + d*n % 10^k = d*n := by rw [mul_comm, Nat.div_add_mod]
  have he' : d*n / 10^k * 10^k + (d*n % 10^k + d) = d*(n+1) := by
    rw [← add_assoc, he, mul_add, mul_one]
  have h1 := S_append (a := d*n / 10^k) hr
  have h2 := S_append (a := d*n / 10^k) hs
  rw [he] at h1
  rw [he'] at h2
  omega
theorem stable {k c d n m : ℕ} (hc : 0 < c) (_hd : 0 < d) (hnd : ¬ c ∣ d)
    (hb : c*d < 10^k) (hu : Nat.Coprime c 10) (hn : 10^k ∣ (c*n+1)) (hm : 10^k ∣ (c*m+1)) :
    S (d*(n+1)) + S (d*m) = S (d*n) + S (d*(m+1)) := by
  have h : c*n+1 ≡ c*m+1 [MOD 10^k] :=
    (Nat.modEq_zero_iff_dvd.mpr hn).trans (Nat.modEq_zero_iff_dvd.mpr hm).symm
  have h' : n ≡ m [MOD 10^k] :=
    Nat.ModEq.cancel_left_of_coprime (hu.pow_right k).symm (Nat.ModEq.add_right_cancel' 1 h)
  have e : d*n % 10^k = d*m % 10^k := h'.mul_left d
  have a := stable_digit hc hnd hb hn
  have b := stable_digit hc hnd hb hm
  rw [e] at a
  omega
end Smith
