import Entropy405
namespace Bruckman

private theorem middle {n k : ℕ} (h : 1 ≤ k) (hk : k < n) : n ≤ n.choose k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    by_cases he : k = n
    · subst k
      rw [← Nat.choose_symm (by omega : n ≤ n+1)]
      simp
    obtain _ | k := k
    · omega
    rw [Nat.choose]
    have := Nat.choose_pos (by omega : k ≤ n)
    have := ih (k := k+1) (by omega) (by omega)
    omega

theorem leC {d n k : ℕ} (h : 1 ≤ k) (hk : k < n) : n ≤ C d n k := by
  induction d with
  | zero => exact middle h hk
  | succ d ih => exact ih.trans (middle h (hk.trans_le ih))

theorem posC {d n k : ℕ} (h : 1 ≤ k) (hk : k < n) : 0 < C d n k :=
  (show 0 < n by omega).trans_le (leC h hk)

theorem interior {d n k : ℕ} (hn : 2 ≤ n) (h : MaxAt d n k) : 1 ≤ k ∧ k < n := by
  have hz : C d n 0 = 1 := by cases d <;> simp [C]
  have he : C d n n ≤ 1 := by
    clear h hz
    induction d with
    | zero => simp [C]
    | succ d ih => rw [C, Nat.choose_eq_zero_of_lt (show C d n n < n from lt_of_le_of_lt ih hn)]; omega
  have hm := (leC (d := d) (k := 1) le_rfl hn).trans (h.2 1 (by omega))
  have := h.1
  by_cases h0 : k = 0
  · subst k; omega
  by_cases h1 : k = n
  · subst k; omega
  omega

private theorem coarse {N n k : ℕ} (hk : k ≤ n) (hn : n ≤ N) :
    N^k ≤ N.choose k * ((n+1)^2)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ N-k := by omega
    have h2 : N ≤ (N-k)*(n+1) := by nlinarith [Nat.sub_add_cancel (show k ≤ N by omega)]
    rw [pow_succ, pow_succ ((n+1)^2)]
    calc
      _ ≤ N.choose k * ((n+1)^2)^k * ((N-k)*(n+1)) := Nat.mul_le_mul (ih (by omega)) h2
      _ = N.choose k * (N-k) * (n+1) * ((n+1)^2)^k := by ring
      _ = N.choose (k+1) * (k+1) * (n+1) * ((n+1)^2)^k := by rw [Nat.choose_succ_right_eq]
      _ ≤ N.choose (k+1) * (n+1) * (n+1) * ((n+1)^2)^k := by gcongr; omega
      _ = _ := by ring
private theorem single_step {k n N : ℕ} (hk : 1 ≤ k) (hkn : k < n) (hn : n ≤ N) :
    |Real.log (N.choose k) - k * Real.log N| ≤ 2 * k * Real.log (n+1) := by
  have hc : (0 : ℝ) < N.choose k := by exact_mod_cast Nat.choose_pos (hkn.le.trans hn)
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have upper := Real.log_le_log hc (show (N.choose k:ℝ) ≤ (N:ℝ)^k by exact_mod_cast Nat.choose_le_pow N k)
  rw [Real.log_pow] at upper
  rw [abs_of_nonpos (sub_nonpos.mpr upper)]
  have hb : (N:ℝ)^k ≤ (N.choose k : ℝ) * (((n:ℝ)+1)^2)^k := by
    exact_mod_cast coarse (N := N) (n := n) (k := k) hkn.le hn
  have lower := Real.log_le_log (pow_pos hN k) hb
  rw [Real.log_pow, Real.log_mul hc.ne' (by positivity), Real.log_pow, Real.log_pow] at lower
  push_cast at lower
  linarith


private theorem iterate_step (d : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (ih : ∀ n k : ℕ, 1 ≤ k → k < n →
      |Real.log (C d n k) - (n:ℝ)^(d+1) * F d ((k:ℝ)/n)| ≤ B * (n:ℝ)^d * Real.log (n+1))
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    |Real.log (C (d+1) n k) - (n:ℝ)^(d+1+1) * F (d+1) ((k:ℝ)/n)| ≤
      (B+2) * (n:ℝ)^(d+1) * Real.log (n+1) := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (hk.trans hkn.le)
  have hn0 : (n:ℝ) ≠ 0 := by linarith
  have hk' : (k:ℝ) ≤ n := by exact_mod_cast hkn.le
  have hL := Real.log_nonneg (show (1:ℝ) ≤ n + 1 by linarith)
  have hp : (k:ℝ) ≤ (n:ℝ)^(d+1) := hk'.trans (le_self_pow₀ hn (by omega))
  have heq : (n:ℝ)^(d+1+1) * F (d+1) ((k:ℝ)/n) =
      (k:ℝ) * ((n:ℝ)^(d+1) * F d ((k:ℝ)/n)) := by
    unfold F
    rw [pow_succ _ (d+1), pow_succ ((k:ℝ)/n)]
    generalize ((k:ℝ)/n)^d = x
    generalize H ((k:ℝ)/n) = y
    field_simp
  rw [heq,C]
  refine (abs_sub_le _ ((k:ℝ) * Real.log (C d n k)) _).trans ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  calc
    _ ≤ 2 * k * Real.log (n+1) + k * (B * (n:ℝ)^d * Real.log (n+1)) :=
      add_le_add (single_step hk hkn (leC hk hkn)) (mul_le_mul_of_nonneg_left (ih n k hk hkn) (by positivity))
    _ ≤ 2 * (n:ℝ)^(d+1) * Real.log (n+1) + n * (B * (n:ℝ)^d * Real.log (n+1)) := by gcongr
    _ = _ := by ring

theorem iter_error (d : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ n k : ℕ, 1 ≤ k → k < n →
    |Real.log (C d n k) - (n:ℝ)^(d+1) * F d ((k:ℝ)/n)| ≤ B * (n:ℝ)^d * Real.log (n+1) := by
  induction d with
  | zero =>
    obtain ⟨A,hA,h⟩ := entropy_error
    exact ⟨A,hA,by simpa [C,F] using h⟩
  | succ d ih =>
    obtain ⟨B,hB,h⟩ := ih
    exact ⟨B+2,by positivity,iterate_step d B hB h⟩
end Bruckman

