import Q476.GeomRankLimit

namespace Q476.GenericMixedSign

open GeomRankLimit Filter

variable (H : ℕ → ℕ → ℕ) (a b c u v w : ℝ) (N : ℕ)
    (h : ∀ i j : ℕ, N ≤ i → N ≤ j →
      (H i j : ℝ) = a * (i : ℝ)^2 + b * (j : ℝ)^2 + c * i * j + u * i + v * j + w)
include h

/-- The vertical quadratic lower bound gives b > 0. Comparing one vertical
    step with r horizontal steps gives 2b ≤ cr. -/
theorem positive (s : ℕ) (lower : ∀ n : ℕ, n*n ≤ H N (s*n+N))
    (r : ℕ) (step : ∀ j : ℕ, H N (j+1) ≤ H (N+r) j) : 0 < c := by
  have square : HasLeading (fun n => n*n) 1 := by
    refine ⟨0, 0, 0, fun n _ => ?_⟩
    simp [pow_two]
  have vertical : HasLeading (fun n => H N (s*n+N)) (b * (s : ℝ)^2) := by
    refine ⟨(2*b*N+c*N+v)*s, a*(N : ℝ)^2+b*(N : ℝ)^2+c*N*N+u*N+v*N+w, 0, ?_⟩
    intro n _
    change (H N (s*n+N) : ℝ) = _
    rw [h N (s*n+N) le_rfl (Nat.le_add_left _ _), Nat.cast_add, Nat.cast_mul]
    ring
  have growth := square.mono vertical ⟨0, fun n _ => lower n⟩
  have hb : 0 < b := by
    apply lt_of_not_ge
    intro nonpos
    exact (not_le_of_gt zero_lt_one)
      (growth.trans (mul_nonpos_of_nonpos_of_nonneg nonpos (sq_nonneg _)))
  apply lt_of_not_ge
  intro hc
  have slope : 0 < 2*b - c*r :=
    sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hc (Nat.cast_nonneg _))
      (by positivity))
  obtain ⟨j, hj⟩ := exists_nat_gt (max (N : ℝ)
    ((a*((N : ℝ)+r)^2 - a*(N : ℝ)^2 + u*r - b - c*N - v) / (2*b-c*r)))
  obtain ⟨large, strict⟩ := max_lt_iff.mp hj
  have hn : N ≤ j := Nat.cast_le.mp large.le
  have le : (H N (j+1) : ℝ) ≤ H (N+r) j := Nat.cast_le.mpr (step j)
  rw [h N (j+1) le_rfl (by omega), h (N+r) j (by omega) hn] at le
  push_cast at le
  linarith only [le, (div_lt_iff₀ slope).mp strict]

/-- A positive mixed coefficient is the eventual integral mixed difference. -/
theorem difference (hc : 0 < c) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ᶠ n : ℕ in atTop,
      H (n+1) (n+1) + H n n = H (n+1) n + H n (n+1) + D := by
  have diff (n : ℕ) (hn : N ≤ n) :
      (H (n+1) (n+1) : ℝ) + H n n = (H (n+1) n : ℝ) + H n (n+1) + c := by
    have next : N ≤ n+1 := by omega
    rw [h _ _ next next, h _ _ hn hn, h _ _ next hn, h _ _ hn next]
    push_cast
    ring
  have strict : H (N+1) N + H N (N+1) < H (N+1) (N+1) + H N N := by
    have lt : (H (N+1) N : ℝ) + H N (N+1) < (H (N+1) (N+1) : ℝ) + H N N := by
      linarith only [diff N le_rfl, hc]
    exact_mod_cast lt
  let D := H (N+1) (N+1) + H N N - (H (N+1) N + H N (N+1))
  have value : c = (D : ℝ) := by
    unfold D
    rw [Nat.cast_sub strict.le, Nat.cast_add, Nat.cast_add]
    linarith only [diff N le_rfl]
  refine ⟨D, Nat.sub_pos_of_lt strict, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  have eq := diff n hn
  rw [value] at eq
  exact_mod_cast eq

end Q476.GenericMixedSign
