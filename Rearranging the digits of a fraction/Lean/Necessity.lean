import Base
namespace Israel

private lemma digits_mod (x : ℕ) : x ≡ (Nat.digits 10 x).sum [MOD 3] := by
  have aux (l : List ℕ) : Nat.ofDigits 10 l ≡ l.sum [MOD 3] := by
    induction l with
    | nil => exact Nat.ModEq.refl 0
    | cons a l ih =>
      rw [Nat.ofDigits_cons, List.sum_cons]
      simpa using (Nat.ModEq.refl (n := 3) a).add ((show 10 ≡ 1 [MOD 3] by decide).mul ih)
  simpa only [Nat.ofDigits_digits] using aux (Nat.digits 10 x)

theorem necessary (n : ℕ) (hn:0<n) (_ht:¬10 ∣ n) (hi:Set.Infinite {m | Solution n m}) : Good n := by
  obtain ⟨m, hm⟩ := hi.nonempty
  change Solution n m at hm
  obtain ⟨_, _, X, k, hX, hlast, he, hp⟩ := hm
  constructor
  · intro h
    have hn1 : n ≡ 1 [MOD 3] := h
    have h1 : X ≡ m [MOD 3] := by
      have a := hn1.mul (Nat.ModEq.refl X)
      rw [he, one_mul] at a
      exact a.symm.trans (by simpa using (Nat.ModEq.refl m).mul ((show 10 ≡ 1 [MOD 3] by decide).pow k))
    have hs := hp.sum_eq
    rw [List.sum_append] at hs
    have b := digits_mod X
    rw [hs] at b
    have c : m ≡ m+1 [MOD 3] := h1.symm.trans (b.trans ((digits_mod m).symm.add ((digits_mod n).symm.trans hn1)))
    unfold Nat.ModEq at c
    omega
  · have hl : len X = len m + len n := by simpa [len] using hp.length_eq
    have hx : 0 < X := lt_of_lt_of_le (by positivity) hX
    have ha : 10^(len n+len X) < (10:ℕ)^(len m+k+2) := calc
      _ = 10^len n * 10^len X := pow_add _ _ _
      _ ≤ (10*n)*(10*X) := Nat.mul_le_mul (Nat.base_pow_length_digits_le 10 n (by decide) hn.ne') (Nat.base_pow_length_digits_le 10 X (by decide) hx.ne')
      _ = m*(10^k*100) := by rw [show 10*n*(10*X)=n*X*(100) by ring, he]; ring
      _ < 10^len m*(10^k*100) := Nat.mul_lt_mul_of_pos_right (Nat.lt_base_pow_length_digits (m:=m) (b:=10) (by decide)) (by positivity)
      _ = _ := by rw [pow_add, pow_add]; ring
    have hb := (Nat.pow_lt_pow_iff_right (by decide : 1 < (10:ℕ))).mp ha
    have hk : 2*len n-1 ≤ k := by omega
    have hh : ∃ p : ℕ, (p=2 ∨ p=5) ∧ ¬p ∣ X := by
      by_cases H : 2 ∣ X
      · refine ⟨5, Or.inr rfl, fun h => hlast ?_⟩
        exact (show Nat.Coprime 2 5 by decide).mul_dvd_of_dvd_of_dvd H h
      · exact ⟨2, Or.inl rfl, H⟩
    obtain ⟨p, hp', hpx⟩ := hh
    have pp : Nat.Prime p := by rcases hp' with rfl|rfl <;> decide
    have pd : p ∣ 10 := by rcases hp' with rfl|rfl <;> decide
    refine ⟨p, hp', (pow_dvd_pow p hk).trans ?_⟩
    apply ((pp.coprime_iff_not_dvd.mpr hpx).pow_left k).dvd_of_dvd_mul_right
    rw [he]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd pd k) _
end Israel

