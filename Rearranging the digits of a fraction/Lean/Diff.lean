import Mathlib
namespace Israel
variable {G : Type*} [AddCommGroup G] (f : ℕ → G)
private def Block (b : ℕ) : Prop :=
  ∀ y j : ℕ, j < b → f (b*y+j) = f y + f j

private theorem square_block {b : ℕ} (h : Block f b) : Block f (b^2) := by
  intro y j hj
  have hp : 0 < b := Nat.pos_of_ne_zero (by intro he; simp [he] at hj)
  have hl : j/b < b := (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [pow_two] using hj)
  have hm := Nat.mod_lt j hp
  have hd : b*(j/b)+j%b = j := Nat.div_add_mod j b
  calc
    _ = f (b*(b*y+j/b)+j%b) := by congr 1; rw [pow_two, mul_add, ← mul_assoc, add_assoc, hd]
    _ = _ := by rw [h _ _ hm, h _ _ hl, add_assoc, ← h _ _ hm, hd]

theorem diff_zero (n : ℕ) (hn : (2 ∣ n ∧ ¬ 5 ∣ n) ∨ n = 5) (h3 : n % 3 ≠ 1)
    (h0 : f 0 = 0) (h10 : ∀ y j : ℕ, j < 10 → f (10*y+j) = f y + f j)
    (hb : ∀ y j : ℕ, j < n → f (n*y+j) = f y + f j) : ∀ x, f x = 0 := by
  have np : 0 < n := by omega
  obtain ⟨b, he, h5, h⟩ : ∃ b : ℕ, 2 ∣ b ∧ ¬ 5 ∣ b ∧ Block f b := by
    rcases hn with ⟨h1,h2⟩ | rfl
    · exact ⟨n,h1,h2,hb⟩
    refine ⟨2, by decide, by decide, ?_⟩
    intro y j hj
    calc
      f (2*y+j) = f (5*(2*y+j)) := by simpa [h0] using (hb (2*y+j) 0 (by decide)).symm
      _ = f (10*y+5*j) := by congr 1; ring
      _ = _ := by rw [h10 _ _ (by omega)]; congr 1; simpa [h0] using hb j 0 (by decide)
  let q := ((b^2)^2)^2
  have hq : Block f q := square_block f (square_block f (square_block f h))
  have hlarge : 20 < q := by
    have h2 : 2 ≤ b := by omega
    exact lt_of_lt_of_le (show 20 < (((2:ℕ)^2)^2)^2 by decide)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_le_pow_left h2 2) 2) 2)
  have hmod : q*2 % 10 = 2 := by
    have hh : b%10 = 2 ∨ b%10 = 4 ∨ b%10 = 6 ∨ b%10 = 8 := by omega
    change (((b^2)^2)^2)*2 % 10 = 2
    rw [Nat.mul_mod, Nat.pow_mod, Nat.pow_mod (b^2), Nat.pow_mod b]
    rcases hh with hh|hh|hh|hh <;> rw [hh] <;> decide
  let a := q*2/10
  have ha : q*2 = 10*a+2 := by unfold a; omega
  have shift (j : ℕ) (hj : j ≤ 20) : f (10*a+2+j) = f 2 + f j := by
    rw [← ha, hq _ _ (by omega)]
  have fa : f a = 0 := by
    have hh := shift 0 (by decide)
    rw [Nat.add_zero, h10 _ _ (by decide), h0, add_zero] at hh
    exact add_right_cancel (hh.trans (zero_add _).symm)
  have jump (i : ℕ) (hi : i ≤ 7) : f (i+2) = f 2 + f i := by
    have hh := shift i (by omega)
    rw [Nat.add_assoc, Nat.add_comm 2 i, h10 _ _ (by omega), fa, zero_add] at hh
    exact hh
  have delta (k : ℕ) (hk : k ≤ 1) : f (10*(k+1)) - f (10*k+9) = f 2 - f 1 := by
    have h1 := shift (10*k+9) (by omega)
    have h2 := shift (10*(k+1)) (by omega)
    rw [show 10*a+2+(10*k+9) = 10*(a+k+1)+1 by omega, h10 _ _ (by decide)] at h1
    rw [show 10*a+2+10*(k+1) = 10*(a+k+1)+2 by omega, h10 _ _ (by decide)] at h2
    calc
      _ = (f 2 + f (10*(k+1))) - (f 2 + f (10*k+9)) := by abel
      _ = _ := by rw [← h1, ← h2]; abel
  have d (k : ℕ) (hk : k ≤ 1) : f (k+1) - (f k + f 9) = f 2 - f 1 := by
    have hd := delta k hk
    rw [h10 _ _ (by decide), ← Nat.add_zero (10*(k+1)), h10 _ _ (by decide), h0, add_zero] at hd
    exact hd
  have f9 : f 9 = 0 := by
    have hd : f 2 - (f 1 + f 9) = f 2 - f 1 := d 1 (by decide)
    exact add_left_cancel ((sub_right_inj.mp hd).trans (add_zero _).symm)
  have f2 : f 2 = f 1 + f 1 := by
    have hd := d 0 (by decide)
    simp only [h0, f9, zero_add, sub_zero, Nat.zero_add] at hd
    exact (sub_eq_iff_eq_add.mp hd.symm)
  have small (i : ℕ) (hi : i < 10) : f i = i • f 1 := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      match i with
      | 0 => simp [h0]
      | 1 => simp
      | i+2 =>
        rw [jump i (by omega), ih i (by omega) (by omega), add_smul, two_smul, f2, add_comm]
  have nine : (9 : ℕ) • f 1 = 0 := (small 9 (by decide)).symm.trans f9
  have ten : (10 : ℕ) • f 1 = f 1 := by
    rw [show (10:ℕ) = 9+1 by decide, add_smul, nine, one_smul, zero_add]
  have allx (x : ℕ) : f x = x • f 1 := by
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      by_cases hx : x < 10
      · exact small x hx
      have hm := Nat.mod_lt x (show 0 < 10 by decide)
      calc
        _ = f (10*(x/10)+x%10) := by rw [Nat.div_add_mod]
        _ = _ := by
          rw [h10 _ _ hm, ih _ (by omega), small _ hm]
          conv => rhs; lhs; rw [← Nat.div_add_mod x 10]
          rw [add_smul, mul_comm 10, mul_smul, ten]
  have nn : (n-1) • f 1 = 0 := by
    have hh : f n = f 1 := by simpa [h0] using hb 1 0 np
    have hnn : (n-1+1) • f 1 = f 1 := by rw [Nat.sub_add_cancel np, ← allx, hh]
    rw [add_smul, one_smul] at hnn
    exact add_right_cancel (hnn.trans (zero_add _).symm)
  have hdiv : addOrderOf (f 1) ∣ 9 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr nine
  have hdiv' : addOrderOf (f 1) ∣ n-1 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr nn
  have hcop : Nat.Coprime (n-1) 9 := by
    have hp : Nat.Coprime 3 (n-1) := (Nat.prime_three.coprime_iff_not_dvd).mpr (by omega)
    exact hp.symm.pow_right 2
  have hh : addOrderOf (f 1) ∣ 1 := by simpa only [hcop.gcd_eq_one] using Nat.dvd_gcd hdiv' hdiv
  have h1 : f 1 = 0 := by simpa using (addOrderOf_dvd_iff_nsmul_eq_zero.mp hh)
  intro x
  rw [allx, h1, smul_zero]
end Israel

