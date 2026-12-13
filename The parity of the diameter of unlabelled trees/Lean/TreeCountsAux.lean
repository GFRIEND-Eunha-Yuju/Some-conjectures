import TreeBase
noncomputable section
namespace Walsh
open Finset
theorem bHeight_nonneg (n h : ℕ) : 0 ≤ bHeight n h := by
  unfold bHeight
  exact div_nonneg (add_nonneg (sum_nonneg fun k _ =>
    mul_nonneg (rHeight_nonneg _ _) (rHeight_nonneg _ _))
    (by split; exact rHeight_nonneg _ _; exact le_rfl)) (by norm_num)

theorem bHeight_eq_zero (n h : ℕ) (he : n ≤ h) : bHeight n h = 0 := by
  unfold bHeight
  rw [sum_eq_zero, rHeight_eq_zero (n/2) h (by omega)]
  · simp
  intro k hk
  rw [rHeight_eq_zero (n-k) h (by omega), mul_zero]

theorem cHeight_upper (n h : ℕ) : cHeight n h ≤ rHeight n h := by
  cases h with
  | zero => exact le_rfl
  | succ h =>
    rw [cHeight]
    exact sub_le_self _ (sum_nonneg fun k _ => mul_nonneg (rHeight_nonneg _ _)
      (sum_nonneg fun i _ => rHeight_nonneg _ _))

namespace Aux
section
variable (bridge : ∀ n h : ℕ,
    (∑ k ∈ range (n+1), rLe k h * rHeight (n-k) h) ≤ rHeight n (h+1) ∧
    rHeight n (h+1) ≤ (∑ k ∈ range (n+1), rLe k (h+1) * rHeight (n-k) h) ∧
    (∑ k ∈ range (n+1), rLe k h * bHeight (n-k) h) ≤ cHeight n (h+1) ∧
    cHeight n (h+1) ≤ (∑ k ∈ range (n+1), rLe k (h+1) * bHeight (n-k) h))
include bridge

theorem rHeight_upper (n h : ℕ) :
    rHeight n (h+1) ≤ ∑ k ∈ range (n+1), r k * rHeight (n-k) h :=
  (bridge n h).2.1.trans (sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_right (rLe_le_r _ _) (rHeight_nonneg _ _))

theorem insert_upper (n h : ℕ) :
    cHeight n (h+1) ≤ ∑ k ∈ range (n+1), r k * bHeight (n-k) h :=
  (bridge n h).2.2.2.trans (sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_right (rLe_le_r _ _) (bHeight_nonneg _ _))

theorem insert_lower (n h : ℕ) :
    (∑ k ∈ (range (n+1)).filter (fun k => k ≤ h+1), r k * bHeight (n-k) h) ≤ cHeight n (h+1) := by
  refine le_trans ?_ (bridge n h).2.2.1
  rw [sum_filter]
  apply sum_le_sum; intro k _
  split
  · rename_i he; rw [rLe_eq_r k h he]
  · exact mul_nonneg (rLe_nonneg _ _) (bHeight_nonneg _ _)

theorem cHeight_nonneg (n h : ℕ) : 0 ≤ cHeight n h := by
  cases h with
  | zero => rw [cHeight]; exact rHeight_nonneg n 0
  | succ h => exact (sum_nonneg fun k _ => mul_nonneg (rLe_nonneg _ _)
      (bHeight_nonneg _ _)).trans (bridge n h).2.2.1

theorem cHeight_eq_zero (n h : ℕ) (he : n ≤ h) : cHeight n h = 0 := by
  exact le_antisymm ((cHeight_upper n h).trans (rHeight_eq_zero n h he).le)
    (cHeight_nonneg bridge n h)

theorem bHeight_shift (n h : ℕ) : bHeight n h ≤ rHeight (n+1) (h+1) := by
  refine le_trans ?_ (((bridge (n+1) h).2.2.1).trans (cHeight_upper _ _))
  have ht := single_le_sum (s := range (n+1+1))
    (f := fun k => rLe k h * bHeight (n+1-k) h)
    (fun k _ => mul_nonneg (rLe_nonneg _ _) (bHeight_nonneg _ _))
    (show 1 ∈ range (n+1+1) by simp)
  simpa using ht

end
section
variable (gap : ∀ n h, rHeight n h = 0 ∨ 1 ≤ rHeight n h)
include gap
theorem bHeight_upper (n h : ℕ) :
    bHeight n h ≤ ∑ k ∈ range (n+1), rHeight k h * rHeight (n-k) h := by
  unfold bHeight
  have ht := single_le_sum (s := range (n+1))
    (f := fun k => rHeight k h * rHeight (n-k) h)
    (fun k _ => mul_nonneg (rHeight_nonneg _ _) (rHeight_nonneg _ _))
    (show n / 2 ∈ range (n+1) by rw [mem_range]; omega)
  split
  · rename_i he
    obtain ⟨j,hj⟩ := he
    rw [show n - n/2 = n/2 by omega] at ht
    rcases gap (n/2) h with hh|hh <;> nlinarith
  · have hn := mul_nonneg (rHeight_nonneg (n/2) h) (rHeight_nonneg (n-n/2) h)
    linarith
end
end Aux
end Walsh

