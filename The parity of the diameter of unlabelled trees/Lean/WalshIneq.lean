import Mathlib

/-! Finite counting inequalities for central and bicentral trees by height. -/

open Finset
namespace Walsh

noncomputable def bt (B : ℕ → ℕ → ℝ) (m H : ℕ) : ℝ :=
  ∑ h ∈ (range (m + 1)).filter (H ≤ ·), B m h

variable {B C : ℕ → ℕ → ℝ} {b c r : ℕ → ℝ} {H : ℕ → ℕ}

theorem bt_nonneg (hB : ∀ m h, 0 ≤ B m h) (m H : ℕ) : 0 ≤ bt B m H :=
  sum_nonneg fun h _ => hB m h

theorem bt_le (hB : ∀ m h, 0 ≤ B m h)
    (hb : ∀ m, b m = ∑ h ∈ range (m + 1), B m h) (m H : ℕ) :
    bt B m H ≤ b m := by
  rw [hb, bt]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun h _ _ => hB m h)

theorem bt_compl (hb : ∀ m, b m = ∑ h ∈ range (m + 1), B m h) (m H : ℕ) :
    b m - bt B m H = ∑ h ∈ (range (m + 1)).filter (· < H), B m h := by
  rw [sub_eq_iff_eq_add, add_comm, hb, bt]
  simpa only [not_le] using
    (sum_filter_add_sum_filter_not (range (m + 1)) (fun h => H ≤ h) (B m)).symm

/-- Insert the root of a small decoration between the two central vertices.
Only heights large enough to make the two original branches recoverable are used. -/
theorem ineq_lower (hr : ∀ k, 0 ≤ r k) (hB : ∀ m h, 0 ≤ B m h)
    (hC : ∀ m h, 0 ≤ C m h) (h0 : ∀ m h, m ≤ h → C m h = 0)
    (hc : ∀ m, c m = ∑ h ∈ range (m + 1), C m h)
    (hl : ∀ n h, ∑ k ∈ (range (n + 1)).filter (· ≤ h + 1),
      r k * B (n - k) h ≤ C n (h + 1))
    (hH : Monotone H) (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k => 2 * k ≤ n ∧ k ≤ H (n / 2)),
      r k * bt B (n - k) (H (n - k)) ≤ c n := by
  let S := (range (n + 1)).filter (fun k => 2 * k ≤ n ∧ k ≤ H (n / 2))
  calc
    _ ≤ ∑ k ∈ S, ∑ h ∈ range (n + 1),
          if k ≤ h + 1 then r k * B (n - k) h else 0 := by
      refine sum_le_sum fun k hk => ?_
      obtain ⟨_, hk1, hk2⟩ := mem_filter.mp hk
      rw [bt, mul_sum, ← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg
      · intro h hh
        obtain ⟨hh1,hh2⟩ := mem_filter.mp hh
        have hk3 := hk2.trans (hH (show n / 2 ≤ n - k by omega))
        simp only [mem_range] at hh1
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩
      · exact fun h _ _ => mul_nonneg (hr k) (hB _ h)
    _ ≤ ∑ h ∈ range (n + 1), C n (h + 1) := by
      rw [sum_comm]
      refine sum_le_sum fun h _ => le_trans ?_ (hl n h)
      rw [← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => mul_nonneg (hr k) (hB _ h))
      intro k hk
      obtain ⟨hk1,hk2⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨(mem_filter.mp hk1).1,hk2⟩
    _ ≤ c n := by
      have e := sum_range_succ' (C n) (n + 1)
      rw [sum_range_succ (C n) (n + 1), h0 n (n + 1) (by omega), add_zero] at e
      rw [hc, e]
      exact le_add_of_nonneg_right (hC _ _)

/-- Delete two maximal branches and count every possible decoration.
Ties between three or more branches may overcount, which suffices for the upper bound. -/
theorem ineq_upper (hz : ∀ m h, m ≤ h → B m h = 0)
    (hc : ∀ m, c m = ∑ h ∈ range (m + 1), C m h)
    (hu : ∀ n h, C n (h + 1) ≤ ∑ k ∈ range (n + 1), r k * B (n - k) h)
    (H : ℕ → ℕ) (n : ℕ) :
    c n ≤ (∑ h ∈ (range (n + 1)).filter (· ≤ H n), C n h) +
      ∑ k ∈ range (n + 1), r k * bt B (n - k) (H n) := by
  rw [hc, ← sum_filter_add_sum_filter_not (range (n + 1)) (fun h => h ≤ H n) (C n)]
  apply add_le_add_right
  calc
    _ = ∑ h ∈ (range n).filter (H n ≤ ·), C n (h + 1) := by
      rw [sum_filter, sum_range_succ', sum_filter]
      simp only [Nat.zero_le, not_true_eq_false, ↓reduceIte, add_zero, not_le,
        Nat.lt_succ_iff]
    _ ≤ ∑ h ∈ (range n).filter (H n ≤ ·),
          ∑ k ∈ range (n + 1), r k * B (n - k) h :=
        sum_le_sum fun h _ => hu n h
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [bt, mul_sum]
      let M := (range (n + 1)).filter (H n ≤ ·)
      trans ∑ h ∈ M, r k * B (n - k) h
      · apply sum_subset
        · intro h hh
          simp only [M, mem_filter, mem_range] at *
          omega
        · intro h hm hh
          simp only [M, mem_filter, mem_range] at hm hh
          rw [hz _ _ (by omega), mul_zero]
      · symm
        apply sum_subset
        · intro h hh
          simp only [M, mem_filter, mem_range] at *
          omega
        · intro h hm hh
          simp only [M, mem_filter, mem_range] at hm hh
          rw [hz _ _ (by omega), mul_zero]

end Walsh
