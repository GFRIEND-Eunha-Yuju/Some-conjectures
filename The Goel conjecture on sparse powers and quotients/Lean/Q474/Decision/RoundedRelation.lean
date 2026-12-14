import Q474.Decision.TracePacking

namespace Q474.Decision

def rounded (B M : ℕ) (w : ℤ) : ℤ := -((B : ℤ) * w / (M : ℤ))

def errorDigit (B M : ℕ) (w : ℤ) : ℕ := ((B : ℤ) * w % (M : ℤ)).toNat

theorem rounded_spec (B : ℕ) {M : ℕ} (hM : 0 < M) (w : ℤ) :
    (errorDigit B M w : ℤ) = rounded B M w * M + w * B ∧ errorDigit B M w < M := by
  have hm : (0 : ℤ) < M := by exact_mod_cast hM
  have hn := Int.emod_nonneg ((B : ℤ) * w) hm.ne'
  have hl := Int.emod_lt_of_pos ((B : ℤ) * w) hm
  constructor
  · unfold errorDigit rounded
    rw [Int.toNat_of_nonneg hn]
    linear_combination Int.emod_add_mul_ediv ((B : ℤ) * w) (M : ℤ)
  · unfold errorDigit
    omega

theorem rounded_le (B : ℕ) {M : ℕ} (hM : 0 < M) {w : ℤ} (hw : w.natAbs ≤ M) :
    (rounded B M w).natAbs ≤ B := by
  obtain ⟨he, hl⟩ := rounded_spec B hM w
  have hm : (0 : ℤ) < M := by omega
  have hw₁ : -(M : ℤ) ≤ w := by omega
  have hw₂ : w ≤ (M : ℤ) := by omega
  have hb : 0 ≤ (B : ℤ) := by omega
  have ht : (errorDigit B M w : ℤ) < M := by omega
  have h₁ : -(B : ℤ) ≤ rounded B M w := by
    apply le_of_mul_le_mul_right _ hm
    nlinarith [mul_le_mul_of_nonneg_right hw₂ hb, Int.natCast_nonneg (errorDigit B M w)]
  have h₂ : rounded B M w < (B : ℤ) + 1 := by
    apply lt_of_mul_lt_mul_right _ hm.le
    nlinarith [mul_le_mul_of_nonneg_right hw₁ hb]
  omega

theorem rounded_exact (B : ℕ) {M : ℕ} (hM : 0 < M) {w : ℤ} (hw : w.natAbs = M) :
    (rounded B M w).natAbs = B := by
  have hm : (M : ℤ) ≠ 0 := by omega
  rcases show w = (M : ℤ) ∨ w = -(M : ℤ) by omega with h | h
  · rw [rounded, h, Int.mul_ediv_cancel _ hm]
    simp
  · rw [rounded, h, show (B : ℤ) * -(M : ℤ) = -(B : ℤ) * M by ring,
      Int.mul_ediv_cancel _ hm]
    simp

theorem rounded_difference {b c M : ℕ} (hbc : b < c) (hc : c < M)
    {w : ℤ} (hw : w.natAbs ≤ M) :
    (rounded b M w - rounded c M w).natAbs ≤ c - b ∧
    (w - (rounded b M w - rounded c M w)).natAbs ≤ M - (c - b) := by
  have hM : 0 < M := by omega
  obtain ⟨eb, lb⟩ := rounded_spec b hM w
  obtain ⟨ec, lc⟩ := rounded_spec c hM w
  have h₁ : -(M : ℤ) ≤ w := by omega
  have h₂ : w ≤ (M : ℤ) := by omega
  have h₃ : 0 ≤ (c : ℤ) - b := by omega
  have h₄ : 0 ≤ (M : ℤ) - (c - b : ℤ) := by omega
  have h₅ : (errorDigit b M w : ℤ) - errorDigit c M w < M := by omega
  have h₆ : (errorDigit c M w : ℤ) - errorDigit b M w < M := by omega
  have hm : 0 < (M : ℤ) := by omega
  have aux (j k : ℤ) (hk : 0 ≤ k) (h : j * M - k * w < M) (h' : k * w - j * M < M) :
      -k ≤ j ∧ j ≤ k := by
    have ht : j < k + 1 := by
      apply lt_of_mul_lt_mul_right _ hm.le
      nlinarith [mul_le_mul_of_nonneg_left h₂ hk]
    have hu : -k - 1 < j := by
      apply lt_of_mul_lt_mul_right _ hm.le
      nlinarith [mul_le_mul_of_nonneg_left h₁ hk]
    omega
  have hu := aux (rounded b M w - rounded c M w) _ h₃
    (by nlinarith only [eb, ec, h₅]) (by nlinarith only [eb, ec, h₆])
  have hv := aux (w - (rounded b M w - rounded c M w)) _ h₄
    (by nlinarith only [eb, ec, h₆]) (by nlinarith only [eb, ec, h₅])
  omega

variable {ι G : Type*} [Fintype ι] [CommGroup G]

def groupWord (x : ι → G) (w : ι → ℤ) : G := ∏ i, x i ^ w i

theorem groupWord_sub (x : ι → G) (u v : ι → ℤ) :
    groupWord x (fun i => u i - v i) = groupWord x u / groupWord x v := by
  simp only [groupWord, zpow_sub, Finset.prod_mul_distrib, Finset.prod_inv_distrib, div_eq_mul_inv]

theorem rounded_power (x : ι → G) (w : ι → ℤ) (hw : groupWord x w = 1)
    (B : ℕ) {M : ℕ} (hM : 0 < M) :
    groupWord x (fun i => rounded B M (w i)) ^ M = ∏ i, x i ^ errorDigit B M (w i) := by
  calc
    _ = groupWord x (fun i => rounded B M (w i)) ^ M * groupWord x w ^ B := by
      rw [hw, one_pow, mul_one]
    _ = _ := by
      rw [groupWord, groupWord, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast,
        ← zpow_mul, ← zpow_mul, ← zpow_add, (rounded_spec B hM (w i)).1]

end Q474.Decision
