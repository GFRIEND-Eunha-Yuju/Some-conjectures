import Factor
import Power

namespace Smith

theorem shift {a : ℕ} (ha : 0 < a) (h : F a ≤ S a) (hmod : S a % 14 = F a % 14) :
    ∃ j : ℕ, F (a * 10^(2*j)) = S (a * 10^(2*j)) := by
  refine ⟨(S a - F a) / 14, ?_⟩
  rw [F_mul ha (by positivity), F_pow (by decide : 0 < 10), F_ten, S_ten]
  omega

theorem F_101 : F 101 = 2 := by
  rw [F_prime (by decide : Nat.Prime 101), S_rec 101]
  norm_num
  rw [S_rec 10]
  norm_num
  rw [S_rec 1]
  norm_num

theorem correct {D t k m i : ℕ} (hd : 0 < D) (ht : 0 < t)
    (hk : 0 < k) (hcost : F D + 2 * F t ≤ 2*k)
    (hm : F m ≤ 45000*k+k)
    (hs : 90008*k ≤ S (D * t^2 * (101^k * m)^2))
    (hi : i = (2 * (2*k + F m)) % 14)
    (hres : S (D * t^2 * (101^k * m)^2) % 14 =
      (F D + 2 * F t + i) % 14) :
    ∃ x : ℕ, k < x ∧ F (D*x^2) = S (D*x^2) := by
  have hmp : 0 < m := by
    by_contra! h
    have : m = 0 := by omega
    simp [this] at hs
    omega
  have hf : F (D * t^2 * (101^k * m)^2) =
      F D + 2 * F t + 2 * (2*k + F m) := by
    rw [F_mul (by positivity) (by positivity), F_mul hd (by positivity), F_pow ht,
      F_pow (by positivity), F_mul (by positivity) hmp,
      F_pow (by decide : 0 < 101), F_101]
    ring
  obtain ⟨j, hj⟩ := shift (a := D * t^2 * (101^k * m)^2) (by positivity)
    (by omega) (by rw [hres, hf, hi, Nat.add_mod_mod])
  refine ⟨t * (101^k * m) * 10^j, ?_, ?_⟩
  · have hk' : k < 101^k := Nat.lt_pow_self (by decide : 1 < 101)
    exact hk'.trans_le ((Nat.le_mul_of_pos_right _ hmp).trans
      ((Nat.le_mul_of_pos_left _ ht).trans (Nat.le_mul_of_pos_right _ (by positivity))))
  · rw [show D * (t * (101^k * m) * 10^j)^2 =
      D * t^2 * (101^k * m)^2 * 10^(2*j) by ring]
    exact hj

end Smith

