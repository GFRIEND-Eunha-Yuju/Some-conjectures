import Mathlib

/-!
Section 4. Once the recovered parameter follows a rational affine recurrence,
its nonnegativity is periodic with period two beyond a computable threshold.
The threshold uses only the first four values and the affine coefficients.
-/

namespace Q472.Mixed.Sign

/-- A bound for a change of sign in a subsequence with nonnegative slope.
The convention for division by zero is harmless since a crossing at positive
slope requires both the initial difference and the intercept to be nonzero. -/
def crossingBound (initial difference intercept : ℚ) : ℕ :=
  ⌈|initial| / min |difference| |intercept|⌉₊ + 1

private theorem upward_crossing {x : ℕ → ℚ} {r c : ℚ}
    (hx : ∀ n, x (n + 1) = r * x n + c) (hr : 0 < r)
    (n : ℕ) (hl : x n ≤ 0) (hu : 0 ≤ x (n + 1)) (hs : x n < x (n + 1)) :
    n < crossingBound (x 0) (x 1 - x 0) c := by
  have hc : 0 < c := by
    rcases hl.eq_or_lt with h | h
    · rw [hx n, h, mul_zero, zero_add] at hs
      exact hs
    · linarith only [hx n, hu, mul_neg_of_pos_of_neg hr h]
  have hfirst : ∀ k : ℕ, x k < x (k + 1) → x 0 < x 1 := by
    intro k
    induction k with
    | zero => exact fun h => h
    | succ k ih =>
      intro h
      change x (k + 1) < x (k + 1 + 1) at h
      apply ih
      by_contra! hrev
      linarith only [h, hx k, hx (k + 1), mul_le_mul_of_nonneg_left hrev hr.le]
  have hd : 0 < x 1 - x 0 := sub_pos.mpr (hfirst n hs)
  have hmin : 0 < min (x 1 - x 0) c := lt_min hd hc
  have prior (k : ℕ) (h : x (k + 1) ≤ 0) : x k ≤ 0 := by
    by_contra! hp
    linarith only [hx k, h, hc, mul_pos hr hp]
  -- Below zero, a contraction gains at least the intercept.
  -- An expansion preserves the lower bound on the previous increment.
  have increment (k : ℕ) : x k ≤ 0 → min (x 1 - x 0) c ≤ x (k + 1) - x k := by
    induction k with
    | zero => exact fun _ => min_le_left _ _
    | succ k ih =>
      intro h
      change x (k + 1) ≤ 0 at h
      rcases le_total r 1 with hsmall | hlarge
      · have hm := mul_le_mul_of_nonpos_right hsmall h
        linarith only [hm, hx (k + 1), min_le_right (x 1 - x 0) c]
      · have hp := ih (prior k h)
        have hm := mul_le_mul_of_nonneg_right hlarge (hmin.le.trans hp)
        linarith only [hm, hp, hx k, hx (k + 1)]
  have growth (k : ℕ) :
      x k ≤ 0 → x 0 + (k : ℚ) * min (x 1 - x 0) c ≤ x k := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro h
      have hp := prior k h
      rw [Nat.cast_succ]
      change x 0 + ((k : ℚ) + 1) * min (x 1 - x 0) c ≤ x (k + 1)
      linarith only [ih hp, increment k hp]
  have small : (n : ℚ) ≤ |x 0| / min |x 1 - x 0| |c| := by
    rw [abs_of_pos hd, abs_of_pos hc]
    apply (le_div_iff₀ hmin).2
    linarith only [growth n hl, hl, neg_le_abs (x 0)]
  have hn : n ≤ ⌈|x 0| / min |x 1 - x 0| |c|⌉₊ := by
    exact_mod_cast small.trans (Nat.le_ceil _)
  exact Nat.lt_succ_of_le hn

/-- A nonnegative slope allows at most one switch, in either direction. -/
theorem nonneg_step {x : ℕ → ℚ} {r c : ℚ}
    (hx : ∀ n, x (n + 1) = r * x n + c) (hr : 0 ≤ r)
    (n : ℕ) (hn : crossingBound (x 0) (x 1 - x 0) c ≤ n) :
    0 ≤ x (n + 1) ↔ 0 ≤ x n := by
  rcases hr.eq_or_lt with hzero | hpos
  · cases n with
    | zero => simp [crossingBound] at hn
    | succ n =>
      rw [hx (n + 1), hx n]
      simp [← hzero]
  constructor
  · intro h
    by_contra! hneg
    exact (not_lt_of_ge hn) (upward_crossing hx hpos n hneg.le h (hneg.trans_le h))
  · intro h
    by_contra! hneg
    have hrec (k : ℕ) : -x (k + 1) = r * (-x k) + (-c) := by
      rw [hx k]
      ring
    have hlt := upward_crossing (x := fun k => -x k) (c := -c) hrec hpos n
      (neg_nonpos.mpr h) (neg_nonneg.mpr hneg.le) (neg_lt_neg (hneg.trans_le h))
    apply (not_lt_of_ge hn)
    simpa only [crossingBound, show -x 1 - -x 0 = -(x 1 - x 0) by ring, abs_neg] using hlt

/-- A threshold in the original index, simultaneously covering both parities. -/
def cutoff (x : ℕ → ℚ) (a b : ℚ) : ℕ :=
  2 * max (crossingBound (x 0) (x 2 - x 0) (a * b + b))
    (crossingBound (x 1) (x 3 - x 1) (a * b + b))

theorem nonneg_period_two {x : ℕ → ℚ} {a b : ℚ}
    (hx : ∀ n, x (n + 1) = a * x n + b)
    (n : ℕ) (hn : cutoff x a b ≤ n) :
    0 ≤ x (n + 2) ↔ 0 ≤ x n := by
  have twice (j k : ℕ) :
      x (j + 2 * (k + 1)) = a ^ 2 * x (j + 2 * k) + (a * b + b) := by
    rw [show j + 2 * (k + 1) = j + 2 * k + 1 + 1 by omega,
      hx (j + 2 * k + 1), hx (j + 2 * k)]
    ring
  have parity (j k : ℕ)
      (hk : crossingBound (x j) (x (j + 2) - x j) (a * b + b) ≤ k) :
      0 ≤ x (j + 2 * k + 2) ↔ 0 ≤ x (j + 2 * k) := by
    rw [show j + 2 * k + 2 = j + 2 * (k + 1) by omega]
    exact nonneg_step (x := fun t => x (j + 2 * t)) (twice j) (sq_nonneg a) k hk
  unfold cutoff at hn
  have hk : max (crossingBound (x 0) (x 2 - x 0) (a * b + b))
      (crossingBound (x 1) (x 3 - x 1) (a * b + b)) ≤ n / 2 := by omega
  have hparity : n = 0 + 2 * (n / 2) ∨ n = 1 + 2 * (n / 2) := by omega
  rcases hparity with he | ho
  · rw [he]
    exact parity 0 (n / 2) ((le_max_left _ _).trans hk)
  · rw [ho]
    exact parity 1 (n / 2) ((le_max_right _ _).trans hk)

theorem eventually_nonneg_period_two {x : ℕ → ℚ} {a b : ℚ}
    (hx : ∀ n, x (n + 1) = a * x n + b) :
    ∃ N : ℕ, ∀ n ≥ N, (0 ≤ x (n + 2) ↔ 0 ≤ x n) :=
  ⟨cutoff x a b, nonneg_period_two hx⟩

end Q472.Mixed.Sign
