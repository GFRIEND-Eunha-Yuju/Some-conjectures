import Mathlib

namespace Q476.Growth

/-- After scaling each step by two, only the bad indices contribute a factor. -/
theorem scaled_window_bound {h : ℕ → ℝ} {bad : ℕ → Prop} [DecidablePred bad]
    {K : ℝ} {N₀ : ℕ} (hK : 1 ≤ K)
    (bound : ∀ i : ℕ, N₀ ≤ i → h (i + 1) ≤ K * h i)
    (half : ∀ i : ℕ, N₀ ≤ i → ¬ bad i → 2 * h (i + 1) ≤ h i)
    {n : ℕ} (hn : N₀ ≤ n) (m : ℕ) :
    2 ^ m * h (n + m) ≤
      (2 * K) ^ ((Finset.range m).filter (fun j => bad (n + j))).card * h n := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hnm : N₀ ≤ n + m := hn.trans (Nat.le_add_right n m)
    rw [pow_succ, ← Nat.add_assoc, mul_assoc, Finset.range_add_one, Finset.filter_insert]
    by_cases hb : bad (n + m)
    · have fresh : m ∉ (Finset.range m).filter (fun j => bad (n + j)) := by simp
      rw [if_pos hb, Finset.card_insert_of_notMem fresh, pow_succ]
      calc
        _ ≤ 2 ^ m * (2 * (K * h (n + m))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (bound (n + m) hnm) (by norm_num)) (by positivity)
        _ = (2 * K) * (2 ^ m * h (n + m)) := by ac_rfl
        _ ≤ (2 * K) *
              ((2 * K) ^ ((Finset.range m).filter (fun j => bad (n + j))).card * h n) :=
          mul_le_mul_of_nonneg_left ih (by linarith only [hK])
        _ = _ := by ac_rfl
    · rw [if_neg hb]
      exact (mul_le_mul_of_nonneg_left (half (n + m) hnm hb)
        (show (0 : ℝ) ≤ 2 ^ m by positivity)).trans ih

/-- A uniform bound on the number of bad steps in every sufficiently late
window of each fixed length contradicts divergence of the heights. -/
theorem decay_contradiction {h : ℕ → ℝ} {bad : ℕ → Prop} [DecidablePred bad]
    {K : ℝ} {R N₀ : ℕ} (hK : 1 ≤ K)
    (high : ∀ t : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → t < h n)
    (bound : ∀ i : ℕ, N₀ ≤ i → h (i + 1) ≤ K * h i)
    (half : ∀ i : ℕ, N₀ ≤ i → ¬ bad i → 2 * h (i + 1) ≤ h i)
    (sparse : ∀ m : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ((Finset.range m).filter (fun j => bad (n + j))).card ≤ R) : False := by
  obtain ⟨m, hpow⟩ := pow_unbounded_of_one_lt ((2 * K) ^ R) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨N, hpos⟩ := high 0
  obtain ⟨M, hcount⟩ := sparse (m + 1)
  let start := N₀ + N + M
  have contract : ∀ n : ℕ, start ≤ n → 2 * h (n + (m + 1)) ≤ h n := by
    intro n hn
    have hnpos := hpos n (by omega)
    have hcard := hcount n (by omega)
    have scaled : 2 ^ m * (2 * h (n + (m + 1))) ≤ 2 ^ m * h n := by
      rw [← mul_assoc, ← pow_succ]
      exact (scaled_window_bound hK bound half (n := n) (by omega) (m + 1)).trans
        (mul_le_mul_of_nonneg_right
          ((pow_le_pow_right₀ (by linarith only [hK] : 1 ≤ 2 * K) hcard).trans hpow.le)
          hnpos.le)
    exact le_of_not_gt fun hgt =>
      (not_lt_of_ge scaled) (mul_lt_mul_of_pos_left hgt (by positivity))
  have bounded : ∀ k : ℕ, h (start + k * (m + 1)) ≤ h start := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      have hstep := contract (start + k * (m + 1)) (by omega)
      have hstart := hpos start (by omega)
      linarith only [hstep, ih, hstart]
  obtain ⟨k, hk⟩ := high (h start)
  exact (not_lt_of_ge (bounded k)) (hk _ (by rw [Nat.mul_succ]; omega))

end Q476.Growth
