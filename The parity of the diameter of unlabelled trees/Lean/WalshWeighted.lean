import WalshIneq

/-! Weighted counting inequalities.  In a small insertion with a decoration of order
k the weight changes by at most err n k.  Large insertions are charged at full weight. -/

open Finset
namespace Walsh

variable {B C B₀ C₀ err : ℕ → ℕ → ℝ} {b c bF r : ℕ → ℝ} {H : ℕ → ℕ}

/-- Only accepted small decorations need be charged for the change of weights.
For each fibre both zero and the old weight less its error are lower bounds. -/
theorem weighted_lower (hr : ∀ k, 0 ≤ r k) (hB₀ : ∀ m h, 0 ≤ B₀ m h)
    (hC : ∀ m h, 0 ≤ C m h) (h0 : ∀ m h, m ≤ h → C m h = 0)
    (hb : ∀ m, b m = ∑ h ∈ range (m + 1), B₀ m h)
    (hc : ∀ m, c m = ∑ h ∈ range (m + 1), C m h)
    (he : ∀ n k, 0 ≤ err n k)
    (hl : ∀ n h, ∑ k ∈ (range (n + 1)).filter (· ≤ h + 1),
      r k * max 0 (B (n - k) h - err n k * B₀ (n - k) h) ≤ C n (h + 1))
    (hH : Monotone H) (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k => 2 * k ≤ n ∧ k ≤ H (n / 2)),
      r k * bt B (n - k) (H (n - k)) ≤ c n +
      ∑ k ∈ (range (n + 1)).filter (fun k => 2 * k ≤ n),
        r k * (err n k * b (n - k)) := by
  let S := (range (n + 1)).filter (fun k => 2 * k ≤ n ∧ k ≤ H (n / 2))
  let D (k h : ℕ) := max 0 (B (n - k) h - err n k * B₀ (n - k) h)
  have hd (k h : ℕ) : 0 ≤ D k h := le_max_left _ _
  calc
    _ ≤ (∑ k ∈ S, ∑ h ∈ range (n + 1),
          if k ≤ h + 1 then r k * D k h else 0) +
          ∑ k ∈ S, r k * (err n k * b (n - k)) := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun k hk => ?_
      obtain ⟨_, hk1, hk2⟩ := mem_filter.mp hk
      have hk3 := hk2.trans (hH (show n / 2 ≤ n - k by omega))
      rw [bt, mul_sum, ← sum_filter]
      let T := (range (n - k + 1)).filter (H (n - k) ≤ ·)
      calc
        _ ≤ ∑ h ∈ T, (r k * D k h + r k * (err n k * B₀ (n - k) h)) := by
          refine sum_le_sum fun h _ => ?_
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp (le_max_right _ _)) (hr k)
        _ ≤ _ := by
          rw [sum_add_distrib, ← mul_sum T (fun h => err n k * B₀ (n-k) h),
            ← mul_sum T (B₀ (n-k))]
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (bt_le hB₀ hb _ _) (he n k)) (hr k))
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun h _ _ => mul_nonneg (hr k) (hd k h))
          intro h hh
          obtain ⟨hh1,hh2⟩ := mem_filter.mp hh
          simp only [mem_range] at hh1
          exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩
    _ ≤ _ := by
      refine add_le_add ?_ ?_
      · rw [sum_comm]
        trans ∑ h ∈ range (n + 1), C n (h + 1)
        · refine sum_le_sum fun h _ => le_trans ?_ (hl n h)
          rw [← sum_filter]
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => mul_nonneg (hr k) (hd k h))
          intro k hk
          obtain ⟨hk1,hk2⟩ := mem_filter.mp hk
          exact mem_filter.mpr ⟨(mem_filter.mp hk1).1,hk2⟩
        · have e := sum_range_succ' (C n) (n + 1)
          rw [sum_range_succ (C n) (n + 1), h0 n (n + 1) (by omega), add_zero] at e
          rw [hc, e]
          exact le_add_of_nonneg_right (hC _ _)
      · refine sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro k hk
          obtain ⟨hk1,hk2,_⟩ := mem_filter.mp hk
          exact mem_filter.mpr ⟨hk1,hk2⟩
        · intro k _ _
          rw [hb]
          exact mul_nonneg (hr k) (mul_nonneg (he n k) (sum_nonneg fun h _ => hB₀ _ h))

/-- The upper bound charges at full weight only the short trees and the large
decorations. The latter retain the height cutoff on the remaining tree. -/
theorem weighted_upper (hr : ∀ k, 0 ≤ r k) (hB₀ : ∀ m h, 0 ≤ B₀ m h)
    (hB : ∀ m h, 0 ≤ B m h) (hBB : ∀ m h, B m h ≤ B₀ m h)
    (hCC : ∀ m h, C m h ≤ C₀ m h) (hz : ∀ m h, m ≤ h → B₀ m h = 0)
    (hb : ∀ m, b m = ∑ h ∈ range (m + 1), B₀ m h)
    (hbF : ∀ m, bF m = ∑ h ∈ range (m + 1), B m h)
    (hc : ∀ m, c m = ∑ h ∈ range (m + 1), C m h)
    (he : ∀ n k, 0 ≤ err n k)
    (hu : ∀ n h, C n (h + 1) ≤ ∑ k ∈ range (n + 1),
      r k * (if 2 * k ≤ n then B (n - k) h + err n k * B₀ (n - k) h else B₀ (n - k) h))
    (H : ℕ → ℕ) (n : ℕ) :
    c n ≤ (∑ h ∈ (range (n + 1)).filter (· ≤ H n), C₀ n h) +
      (∑ k ∈ (range (n + 1)).filter (fun k => 2 * k ≤ n), r k * bF (n - k)) +
      (∑ k ∈ (range (n + 1)).filter (fun k => n < 2 * k), r k * bt B₀ (n - k) (H n)) +
      (∑ k ∈ (range (n + 1)).filter (fun k => 2 * k ≤ n),
        r k * (err n k * b (n - k))) := by
  let D (k h : ℕ) := if 2 * k ≤ n then B (n - k) h + err n k * B₀ (n - k) h
      else B₀ (n - k) h
  have hd (k h : ℕ) : 0 ≤ D k h := by
    unfold D
    split
    · exact add_nonneg (hB _ _) (mul_nonneg (he _ _) (hB₀ _ _))
    · exact hB₀ _ _
  rw [hc, ← sum_filter_add_sum_filter_not (range (n + 1)) (fun h => h ≤ H n) (C n),
    add_right_comm (_ + _) (∑ k ∈ (range (n + 1)).filter (fun k => n < 2 * k), _),
    add_assoc, add_assoc]
  refine add_le_add (sum_le_sum fun h _ => hCC n h) ?_
  calc
    _ = ∑ h ∈ (range n).filter (H n ≤ ·), C n (h + 1) := by
      rw [sum_filter, sum_range_succ', sum_filter]
      simp only [Nat.zero_le, not_true_eq_false, ↓reduceIte, add_zero, not_le, Nat.lt_succ_iff]
    _ ≤ ∑ h ∈ (range n).filter (H n ≤ ·), ∑ k ∈ range (n + 1), r k * D k h :=
        sum_le_sum fun h _ => hu n h
    _ ≤ ∑ k ∈ range (n + 1), r k *
          ∑ h ∈ (range (n - k + 1)).filter (H n ≤ ·), D k h := by
      rw [sum_comm]
      refine sum_le_sum fun k _ => ?_
      rw [mul_sum]
      let A := (range n).filter (H n ≤ ·)
      let T := (range (n - k + 1)).filter (H n ≤ ·)
      trans ∑ h ∈ A ∩ T, r k * D k h
      · apply le_of_eq
        symm
        refine sum_subset inter_subset_left ?_
        intro h ha hh
        have hht : h ∉ T := fun ht => hh (mem_inter.mpr ⟨ha,ht⟩)
        simp only [T, mem_filter, mem_range] at ha hht
        have z := hz (n - k) h (by omega)
        have z' := le_antisymm ((hBB (n - k) h).trans z.le) (hB _ _)
        simp [D, z, z']
      · exact sum_le_sum_of_subset_of_nonneg inter_subset_right
          (fun h _ _ => mul_nonneg (hr k) (hd k h))
    _ ≤ _ := by
      rw [← sum_filter_add_sum_filter_not (range (n + 1)) (fun k => 2 * k ≤ n)]
      simp only [not_le]
      rw [← add_assoc]
      refine add_le_add ?_ ?_
      · rw [← sum_add_distrib]
        refine sum_le_sum fun k hk => ?_
        have hk' := (mem_filter.mp hk).2
        simp only [D, hk', ↓reduceIte, sum_add_distrib, ← mul_sum]
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (add_le_add (bt_le hB hbF _ _)
          (mul_le_mul_of_nonneg_left (bt_le hB₀ hb _ _) (he n k))) (hr k)
      · refine sum_le_sum fun k hk => le_of_eq ?_
        have hk' := (mem_filter.mp hk).2
        simp only [D, not_le.mpr hk', ↓reduceIte, bt]

end Walsh
