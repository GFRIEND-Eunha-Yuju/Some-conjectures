import HamiltonBase

namespace Q404

/-- Growth of the reachable sets. The current bound on the cardinality gives
the bound on the step index directly, without rounding the iteration count. -/
theorem reach_growth (N ν τ γ ξ : ℝ) (S : ℕ → ℝ) (hN : 0 < N)
    (hn : 32 < N * ν ^ 3) (hv : 0 < ν) (ht : ν ≤ τ) (hg : 2 * τ + ξ < γ)
    (hγ : γ < 1) (hξ : 0 < ξ) (hsmall : ξ < ν^2/4)
    (base : γ*N ≤ S 1 + (ξ*N+1)) (bound : ∀ k, S k ≤ N)
    (grow : ∀ k : ℕ, 1 ≤ k → τ*N ≤ S k → S k ≤ (1-τ)*N →
      (S k + ν*N - S (k+1)) * (ν*N) ≤ N * (ξ*N+1 + 2*k)) :
    ∃ k, (1-τ)*N < S k := by
  by_contra! fail
  have hv' : ν < 1 := by linarith
  have hvN : 1 < ν * N := by
    have hh : ν ^ 3 ≤ ν := by
      calc
        ν ^ 3 = ν * ν * ν := by ring
        _ ≤ 1 * 1 * ν := by gcongr
        _ = ν := by ring
    linarith [mul_le_mul_of_nonneg_left hh hN.le]
  have step : ∀ k : ℕ, 1 ≤ k → τ*N ≤ S k →
      (k : ℝ)*ν*N ≤ 2 * S k → ν*N ≤ 2*(S (k+1) - S k) := by
    intro k hk hτ hsize
    have hidx : (k : ℝ)*ν ≤ 2 := by
      apply le_of_mul_le_mul_right _ hN
      linarith [bound k]
    have err : ξ*N+1+2*(k : ℝ) ≤ ν^2*N/2 := by
      apply le_of_mul_le_mul_right _ hv
      linarith [mul_lt_mul_of_pos_right hsmall (mul_pos hN hv)]
    have h := grow k hk hτ (fail k)
    apply le_of_mul_le_mul_right _ (mul_pos hv hN)
    linarith [mul_le_mul_of_nonneg_left err hN.le]
  have estimate (k : ℕ) : τ*N ≤ S (k+1) ∧ ((k : ℝ)+2)*ν*N ≤ 2*S (k+1) := by
    induction k with
    | zero =>
      norm_num
      constructor <;> linarith [mul_lt_mul_of_pos_right hg hN, mul_le_mul_of_nonneg_right ht hN.le]
    | succ k ih =>
      have h := step (k+1) (Nat.succ_pos _) ih.1 (by
        push_cast
        linarith [ih.2])
      push_cast
      constructor <;> linarith [ih.1, ih.2]
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ν)
  have hh := mul_lt_mul_of_pos_right ((div_lt_iff₀ hv).mp hk) hN
  linarith [(estimate k).2, bound (k+1)]

#print axioms reach_growth
end Q404
