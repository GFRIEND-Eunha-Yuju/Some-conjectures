import Mathlib
namespace Q400

private theorem ordered_block {p q : ℕ} (hp : 2*q < p)
    (a b : ℝ) (h₁ : (q : ℝ) ≤ a-b) (h₂ : a-b ≤ (p : ℝ)-q)
    (j : ℤ) (ha : (⌊a⌋ - j) % (p : ℤ) < (q : ℤ))
    (hb : (⌊b⌋ - j) % (p : ℤ) < (q : ℤ)) : False := by
  have hp' : 0 < (p : ℤ) := by omega
  have lo : (q : ℤ) ≤ ⌊a⌋ - ⌊b⌋ := by
    rw [le_sub_iff_add_le, Int.le_floor]
    push_cast
    linarith [Int.floor_le b]
  have hi : ⌊a⌋ - ⌊b⌋ ≤ (p : ℤ) - q := by
    rw [sub_le_iff_le_add]
    exact Int.lt_add_one_iff.mp (Int.floor_lt.mpr (by push_cast; linarith [Int.lt_floor_add_one b]))
  have ua := Int.emod_add_mul_ediv (⌊a⌋ - j) (p : ℤ)
  have ub := Int.emod_add_mul_ediv (⌊b⌋ - j) (p : ℤ)
  have ra := Int.emod_nonneg (⌊a⌋ - j) hp'.ne'
  have rb := Int.emod_nonneg (⌊b⌋ - j) hp'.ne'
  by_cases e : (⌊a⌋ - j) / (p : ℤ) ≤ (⌊b⌋ - j) / (p : ℤ)
  · have := mul_le_mul_of_nonneg_left e hp'.le
    omega
  · have ee : (⌊b⌋ - j) / (p : ℤ) + 1 ≤ (⌊a⌋ - j) / (p : ℤ) := by omega
    have := mul_le_mul_of_nonneg_left ee hp'.le
    rw [mul_add, mul_one] at this
    omega

theorem floor_block {p q : ℕ} (hp : 2*q < p) (hq : 0 < q) (x y t : ℝ)
    (h : (q : ℝ) ≤ |x-y| ∧ |x-y| ≤ (p : ℝ)-q) (j : Fin p)
    (hx : (⌊x+t⌋ - (j.val : ℤ)) % (p : ℤ) < (q : ℤ))
    (hy : (⌊y+t⌋ - (j.val : ℤ)) % (p : ℤ) < (q : ℤ)) : False := by
  rcases le_total y x with e | e
  · rw [abs_of_nonneg (sub_nonneg.mpr e)] at h
    exact ordered_block hp _ _ (by linarith [h.1]) (by linarith [h.2]) _ hx hy
  · rw [abs_of_nonpos (sub_nonpos.mpr e)] at h
    exact ordered_block hp _ _ (by linarith [h.1]) (by linarith [h.2]) _ hy hx

private theorem separate {p q : ℕ} (hp : 2*q < p) (hq : 0 < q) (x y : ℝ)
    (h : ∀ t : ℝ, ⌊x+t⌋ % (p : ℤ) < (q : ℤ) ↔ ⌊y+t⌋ % (p : ℤ) < (q : ℤ))
    (e : x < y) : (p : ℝ) ≤ y-x := by
  by_contra! he
  have hqp : (q : ℝ) < p := by exact_mod_cast (show q < p by omega)
  have f (a : ℝ) (ha : 0 ≤ a) (hb : a < p) :
      ⌊a⌋ % (p : ℤ) < (q : ℤ) ↔ a < q := by
    have u : ⌊a⌋ < (p : ℤ) := Int.floor_lt.mpr (by simpa using hb)
    rw [Int.emod_eq_of_lt (Int.floor_nonneg.mpr ha) u, Int.floor_lt]
    simp
  have h₀ := h (-x)
  rw [f _ (by linarith) (by linarith), f _ (by linarith) (by linarith)] at h₀
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hd := h₀.mp (by linarith)
  have h₁ := h (q-y)
  rw [f _ (by linarith) (by linarith), f _ (by linarith) (by linarith)] at h₁
  linarith [h₁.mp (by linarith)]

theorem floor_eq {p q : ℕ} (hp : 2*q < p) (hq : 0 < q) (x y : ℝ)
    (h : ∀ (t : ℝ) (j : Fin p), ((⌊x+t⌋ - (j.val : ℤ)) % (p : ℤ) < (q : ℤ)) ↔
        ((⌊y+t⌋ - (j.val : ℤ)) % (p : ℤ) < (q : ℤ))) (hne : x ≠ y) : (p : ℝ) ≤ |x-y| := by
  have g (t : ℝ) := h t ⟨0, by omega⟩
  simp only [Nat.cast_zero, sub_zero] at g
  rcases lt_or_gt_of_ne hne with e | e
  · rw [abs_of_neg (sub_neg.mpr e), neg_sub]
    exact separate hp hq x y g e
  · rw [abs_of_pos (sub_pos.mpr e)]
    exact separate hp hq y x (fun t => (g t).symm) e
end Q400
