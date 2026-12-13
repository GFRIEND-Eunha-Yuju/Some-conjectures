import TreeBase

namespace Walsh
open Finset

private theorem rLe_height_one (n : ℕ) (hn : 0 < n) : rLe n 1 = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => exact rLe_one _
    | n+2 =>
        apply mul_left_cancel₀ (show ((n+1 : ℕ) : ℝ) ≠ 0 by positivity)
        rw [rLe_rec]
        have eq : ∀ k ∈ range (n+1), rLe (n+1-k) 1 *
            (∑ d ∈ (k+1).divisors, (d : ℝ) * rLe d 0) = (1 : ℝ) := by
          intro k hk
          have := mem_range.mp hk
          rw [ih (n+1-k) (by omega) (by omega), one_mul]
          rw [sum_eq_single_of_mem 1 (Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩)]
          · simp
          · intro d _ hd
            simp [rLe_base, hd]
        rw [sum_congr rfl eq]
        simp

theorem rHeight_gap
    (lo : ∀ h, (∀ i, rHeight i h = 0 ∨ 1 ≤ rHeight i h) → ∀ n,
      (∑ k ∈ range (n+1), rLe k h * rHeight (n-k) h) ≤ rHeight n (h+1))
    (n h : ℕ) : rHeight n h = 0 ∨ 1 ≤ rHeight n h := by
  have aux : ∀ j m : ℕ, j + 1 < m → 1 ≤ rHeight m (j+1) := by
    intro j
    induction j with
    | zero =>
      intro m hm
      rw [rHeight, rLe_height_one _ (by omega), rLe_base, if_neg (by omega), sub_zero]
    | succ j ih =>
      intro m hm
      have gap : ∀ i, rHeight i (j+1) = 0 ∨ 1 ≤ rHeight i (j+1) := by
        intro i
        rcases le_or_gt i (j+1) with hi | hi
        · exact Or.inl (rHeight_eq_zero i _ hi)
        · exact Or.inr (ih i hi)
      refine le_trans ?_ (lo (j+1) gap m)
      have single := single_le_sum
        (f := fun k => rLe k (j+1) * rHeight (m-k) (j+1))
        (fun k _ => mul_nonneg (rLe_nonneg _ _) (rHeight_nonneg _ _))
        (show 1 ∈ range (m+1) from mem_range.mpr (by omega))
      rw [rLe_one, one_mul] at single
      exact le_trans (ih (m-1) (by omega)) single
  cases h with
  | zero => rw [rHeight, rLe_base]; split <;> simp
  | succ j =>
    rcases le_or_gt n (j+1) with hn | hn
    · exact Or.inl (rHeight_eq_zero n _ hn)
    · exact Or.inr (aux j n hn)

end Walsh
