import Mathlib
noncomputable section
namespace Walsh
open Finset

/-- Euler-transform coefficients, with the root contributing one vertex. -/
def rootStep (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n+2 => (∑ k ∈ range (n+1), rootStep a (n+1-k) *
      (∑ d ∈ (k+1).divisors, (d : ℝ) * a d)) / (n+1 : ℕ)
termination_by n => n
decreasing_by omega

def rLe (n : ℕ) : ℕ → ℝ
  | 0 => if n = 1 then 1 else 0
  | h+1 => rootStep (fun d => rLe d h) n
termination_by h => h

theorem rLe_base (n : ℕ) : rLe n 0 = if n = 1 then 1 else 0 := by rw [rLe]
@[simp] theorem rLe_zero (h : ℕ) : rLe 0 h = 0 := by
  cases h <;> simp [rLe, rootStep]
@[simp] theorem rLe_one (h : ℕ) : rLe 1 h = 1 := by
  cases h <;> simp [rLe, rootStep]

theorem rLe_rec (n h : ℕ) : (n:ℝ) * rLe (n+1) (h+1) =
    ∑ k ∈ range n, rLe (n-k) (h+1) * (∑ d ∈ (k+1).divisors, (d:ℝ) * rLe d h) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [rLe, rootStep, mul_div_cancel₀ _ (by positivity)]
    apply sum_congr rfl
    intro k hk
    rw [rLe]

theorem rLe_nonneg (n h : ℕ) : 0 ≤ rLe n h := by
  induction n using Nat.strong_induction_on generalizing h with
  | ind n ih =>
    cases h with
    | zero => rw [rLe_base]; split <;> norm_num
    | succ h =>
      match n with
      | 0 | 1 => simp
      | n+2 =>
        apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < ↑(n+1 : ℕ) by positivity)
        rw [rLe_rec]
        apply sum_nonneg; intro k hk
        apply mul_nonneg (ih _ (by omega) _)
        apply sum_nonneg; intro d hd
        have hdk := Nat.le_of_dvd (Nat.succ_pos k) (Nat.dvd_of_mem_divisors hd)
        have := mem_range.mp hk
        exact mul_nonneg (by positivity) (ih _ (by omega) _)

theorem rLe_mono (n h : ℕ) : rLe n h ≤ rLe n (h+1) := by
  induction n using Nat.strong_induction_on generalizing h with
  | ind n ih =>
    cases h with
    | zero =>
      rw [rLe_base]; split
      · subst n; simp
      · exact rLe_nonneg _ _
    | succ h =>
      match n with
      | 0 | 1 => simp
      | n+2 =>
        apply le_of_mul_le_mul_left _ (show (0:ℝ) < ↑(n+1 : ℕ) by positivity)
        rw [rLe_rec, rLe_rec]
        apply sum_le_sum; intro k hk
        apply mul_le_mul (ih _ (by omega) _) _ _ (rLe_nonneg _ _)
        · apply sum_le_sum; intro d hd
          have hdk := Nat.le_of_dvd (Nat.succ_pos k) (Nat.dvd_of_mem_divisors hd)
          have := mem_range.mp hk
          exact mul_le_mul_of_nonneg_left (ih _ (by omega) _) (by positivity)
        · exact sum_nonneg fun d _ => mul_nonneg (by positivity) (rLe_nonneg _ _)

theorem rLe_stable (n h : ℕ) (he : n ≤ h+1) : rLe n (h+1) = rLe n h := by
  induction n using Nat.strong_induction_on generalizing h with
  | ind n ih =>
    match n with
    | 0 | 1 => simp
    | n+2 =>
      cases h with
      | zero => omega
      | succ h =>
        apply mul_left_cancel₀ (show (↑(n+1 : ℕ) : ℝ) ≠ 0 by positivity)
        rw [rLe_rec, rLe_rec]
        apply sum_congr rfl; intro k hk
        rw [ih (n+1-k) (by omega) (h+1) (by omega)]
        congr 1; apply sum_congr rfl; intro d hd
        have hdk := Nat.le_of_dvd (Nat.succ_pos k) (Nat.dvd_of_mem_divisors hd)
        have := mem_range.mp hk
        rw [ih d (by omega) h (by omega)]

def rHeight (n : ℕ) : ℕ → ℝ
  | 0 => rLe n 0
  | h+1 => rLe n (h+1) - rLe n h

theorem rHeight_nonneg (n h : ℕ) : 0 ≤ rHeight n h := by
  cases h with
  | zero => exact rLe_nonneg _ _
  | succ h => exact sub_nonneg.mpr (rLe_mono n h)

theorem rHeight_eq_zero (n h : ℕ) (he : n ≤ h) : rHeight n h = 0 := by
  cases h with
  | zero => have : n = 0 := by omega
            simp [this,rHeight]
  | succ h => simp only [rHeight, rLe_stable n h he, sub_self]

def bHeight (n h : ℕ) := ((∑ k ∈ range (n+1), rHeight k h * rHeight (n-k) h) +
   if Even n then rHeight (n/2) h else 0) / 2

def cHeight (n : ℕ) : ℕ → ℝ
  | 0 => rHeight n 0
  | h+1 => rHeight n (h+1) - ∑ k ∈ range (n+1), rHeight (n-k) h * ∑ i ∈ range (h+1), rHeight k i

def r (n : ℕ) := ∑ h ∈ range (n+1), rHeight n h
def b (n : ℕ) := ∑ h ∈ range (n+1), bHeight n h
def c (n : ℕ) := ∑ h ∈ range (n+1), cHeight n h
def u (n : ℕ) := b n + c n

theorem sum_rHeight (n h : ℕ) : ∑ i ∈ range (h+1), rHeight n i = rLe n h := by
  induction h with
  | zero => simp [rHeight]
  | succ h ih => rw [sum_range_succ, ih, rHeight]; ring

theorem rLe_eq_r (n h : ℕ) (he : n ≤ h+1) : rLe n h = r n := by
  unfold r; rw [sum_rHeight]
  have hh : ∀ i, n ≤ i+1 → rLe n i = rLe n (n-1) := by
    intro i hi
    induction i, (show n-1 ≤ i by omega) using Nat.le_induction with
    | base => rfl
    | succ i _ ih => rw [rLe_stable n i (by omega), ih (by omega)]
  rw [hh h he, hh n (by omega)]

theorem rLe_le_r (n h : ℕ) : rLe n h ≤ r n := by
  by_cases h' : n ≤ h+1
  · exact (rLe_eq_r n h h').le
  rw [← rLe_eq_r n n (by omega)]
  exact monotone_nat_of_le_succ (rLe_mono n) (show h ≤ n by omega)
theorem r_nonneg (n : ℕ) : 0 ≤ r n := le_trans (rLe_nonneg _ 0) (rLe_le_r _ _)
@[simp] theorem r_zero : r 0 = 0 := by rw [← rLe_eq_r 0 0 (by omega), rLe_zero]
@[simp] theorem r_one : r 1 = 1 := by rw [← rLe_eq_r 1 0 (by omega), rLe_one]
theorem r_rec (n : ℕ) : (n:ℝ) * r (n+1) =
    ∑ k ∈ range n, r (n-k) * (∑ d ∈ (k+1).divisors, (d:ℝ) * r d) := by
  rw [← rLe_eq_r (n+1) (n+1) (by omega), rLe_rec]
  apply sum_congr rfl; intro k hk
  rw [rLe_eq_r (n-k) (n+1) (by omega)]
  congr 1; apply sum_congr rfl; intro d hd
  have hdk := Nat.le_of_dvd (Nat.succ_pos k) (Nat.dvd_of_mem_divisors hd)
  have := mem_range.mp hk
  rw [rLe_eq_r d n (by omega)]
end Walsh

