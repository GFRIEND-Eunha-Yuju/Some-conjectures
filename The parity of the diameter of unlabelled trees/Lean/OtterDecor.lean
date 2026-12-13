import Mathlib

open Finset Filter Topology
namespace Walsh.Otter

noncomputable def H (r : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ d ∈ n.divisors, (d : ℝ) * r d) / n - r n

variable {r : ℕ → ℝ} {ρ x : ℝ}

private lemma H_eq (h0 : r 0 = 0) (n : ℕ) :
    H r n = ∑ d ∈ n.divisors.erase n, ((d : ℝ) * r d) / n := by
  by_cases hn : n = 0
  · simp [hn, H, h0]
  have hp : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hm : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, hn⟩
  unfold H
  rw [← sum_erase_add _ (fun d : ℕ => (d : ℝ) * r d) hm, add_div, mul_div_cancel_left₀ _ hp,
    add_sub_cancel_right, sum_div]

lemma H_nonneg (h0 : r 0 = 0) (hr : ∀ n, 0 ≤ r n) (n : ℕ) :
    0 ≤ H r n := by
  rw [H_eq h0]
  exact sum_nonneg fun d _ => div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hr d)) (Nat.cast_nonneg _)

private lemma proper_bound {n d : ℕ} (hd : d ∈ n.divisors.erase n) :
    2*d ≤ n ∧ d < n ∧ 0 < n := by
  obtain ⟨hne, hd⟩ := mem_erase.mp hd
  obtain ⟨hdv, hn⟩ := Nat.mem_divisors.mp hd
  have hdn := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdv
  refine ⟨?_, by omega, by omega⟩
  obtain ⟨k, hk⟩ := hdv
  have h2 : 2 ≤ k := by
    by_contra! hlt
    interval_cases k <;> simp_all
  rw [hk, mul_comm 2]
  exact Nat.mul_le_mul_left d h2

private lemma H_large (h0 : r 0 = 0) (hr : ∀ n, 0 ≤ r n) (n N : ℕ) (hn : n < N) :
    H r n ≤ ∑ d ∈ range N, if 2*d ≤ n then r d else 0 := by
  rw [H_eq h0]
  calc
    _ ≤ ∑ d ∈ n.divisors.erase n, if 2*d ≤ n then r d else 0 := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨h, hdn, hp⟩ := proper_bound hd
      rw [ite_eq_left h, div_le_iff₀ (by exact_mod_cast hp : (0 : ℝ) < n), mul_comm (r d)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdn.le) (hr d)
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg (fun d hd => mem_range.mpr ((proper_bound hd).2.1.trans hn)) ?_
      intro d _ _
      split
      · exact hr d
      · exact le_rfl

private lemma mH_large (h0 : r 0 = 0) (hr : ∀ n, 0 ≤ r n) (n N : ℕ) (hn : n < N) :
    (n : ℝ) * H r n ≤ ∑ d ∈ range N, if 2*d ≤ n then (d : ℝ) * r d else 0 := by
  rw [H_eq h0, mul_sum]
  calc
    _ = ∑ d ∈ n.divisors.erase n, if 2*d ≤ n then (d : ℝ) * r d else 0 := by
      refine sum_congr rfl fun d hd => ?_
      obtain ⟨h, _, hp⟩ := proper_bound hd
      rw [ite_eq_left h, mul_div_cancel₀ _ (by exact_mod_cast hp.ne' : (n : ℝ) ≠ 0)]
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg (fun d hd => mem_range.mpr ((proper_bound hd).2.1.trans hn)) ?_
      intro d _ _
      split
      · exact mul_nonneg (Nat.cast_nonneg _) (hr d)
      · exact le_rfl

private lemma geom_bound (g x : ℝ) (hg : 0 ≤ g) (hx : 0 ≤ x) (m N : ℕ) :
    (∑ n ∈ range N, (if m ≤ n then g else 0) * x ^ n) * (1 - x) ≤ g * x ^ m := by
  have eq : (∑ n ∈ range N, (if m ≤ n then g else 0) * x ^ n) * (1 - x) +
      g * x ^ (max m N) = g * x ^ m := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      by_cases hn : m ≤ n
      · rw [ite_eq_left hn, max_eq_right (by omega : m ≤ n + 1), pow_succ]
        rw [max_eq_right hn] at ih
        linarith only [ih]
      · rw [ite_eq_right hn, zero_mul, add_zero, max_eq_left (by omega : n + 1 ≤ m)]
        rw [max_eq_left (by omega : n ≤ m)] at ih
        exact ih
  exact le_of_le_of_eq (le_add_of_nonneg_right (mul_nonneg hg (pow_nonneg hx _))) eq

private lemma sum_dom {f g a : ℕ → ℝ}
    (hf : ∀ n N : ℕ, n < N → f n ≤ ∑ d ∈ range N, if 2*d ≤ n then g d else 0)
    (hg : ∀ n, 0 ≤ g n) (hx : 0 < x) (hx1 : x < 1)
    (ha : ∀ d, g d * x^(2*d) ≤ a d * (1-x)) (N : ℕ) :
    (∑ n ∈ range N, f n * x^n) ≤ ∑ d ∈ range N, a d := by
  calc
    _ ≤ ∑ n ∈ range N, ∑ d ∈ range N, (if 2*d ≤ n then g d else 0) * x^n := by
      refine sum_le_sum fun n hn => ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hf n N (mem_range.mp hn)) (pow_nonneg hx.le _)
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun d _ => ?_
      exact le_of_mul_le_mul_right ((geom_bound (g d) x (hg d) hx.le (2*d) N).trans (ha d))
        (sub_pos.mpr hx1)

lemma H_initial (h0 : r 0 = 0) (hr : ∀ n, 0 ≤ r n) (m : ℕ) :
    (∑ n ∈ range m, H r n * (0.1:ℝ)^n) ≤ ∑ n ∈ range m, r n * (0.1:ℝ)^n := by
  refine sum_dom (a := fun d => r d * (0.1:ℝ)^d) (H_large h0 hr) hr
    (by norm_num) (by norm_num) ?_ m
  intro d
  by_cases hd : d = 0
  · simp [hd, h0]
  rw [two_mul, pow_add, ← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hr d) (by positivity))
  exact (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 0.1) (by norm_num)
    (show 1 ≤ d by omega)).trans (by norm_num)

lemma H_summable (h0 : r 0 = 0) (hr : ∀ n, 0 ≤ r n)
    (hρ : 0 < ρ) (hs : Summable (fun n => r n * ρ^n))
    (hx : 0 < x) (hlt : x^2 < ρ) (hx1 : x < 1) :
    Summable (fun n => H r n * x^n) := by
  let a := fun d => r d * ρ^d / (1-x)
  have hden := sub_pos.mpr hx1
  have ha : Summable a := hs.div_const _
  have hna : ∀ d, 0 ≤ a d := fun d =>
    div_nonneg (mul_nonneg (hr d) (pow_nonneg hρ.le _)) hden.le
  refine summable_of_sum_range_le (fun n => mul_nonneg (H_nonneg h0 hr n) (pow_nonneg hx.le _))
    (c := ∑' n, a n) fun N => ?_
  refine le_trans (sum_dom (a := a) (H_large h0 hr) hr hx hx1 ?_ N) (ha.sum_le_tsum _ (fun i _ => hna i))
  intro d
  dsimp [a]
  rw [div_mul_cancel₀ _ hden.ne', pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg x) hlt.le _) (hr d)

private lemma d_pow (hρ : 0 < ρ) (hρ1 : ρ ≤ 0.38) (d : ℕ) :
    (d : ℝ) * ρ^d ≤ ρ := by
  induction d with
  | zero => simpa using hρ.le
  | succ d ih =>
    by_cases hd : d = 0
    · simp [hd]
    have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    have ht : ((d : ℝ)+1) * ρ ≤ d := by nlinarith
    rw [Nat.cast_succ, pow_succ, mul_comm (ρ^d), ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ht (pow_nonneg hρ.le _)).trans ih

lemma H_moment (h0 : r 0 = 0) (hr : ∀ n, 0 ≤ r n)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 0.38) (hs : HasSum (fun n => r n * ρ^n) 1) :
    Summable (fun n : ℕ => (n:ℝ) * H r n * ρ^n) ∧ (∑' n : ℕ, (n:ℝ) * H r n * ρ^n) < 1 := by
  have hlt : ρ < 1 := by linarith
  have hden := sub_pos.mpr hlt
  have hbound (N : ℕ) : (∑ n ∈ range N, (n:ℝ) * H r n * ρ^n) ≤ ρ / (1-ρ) := by
    refine le_trans (sum_dom (g := fun d => (d:ℝ)*r d) (a := fun d => r d * ρ^d * (ρ/(1-ρ)))
      (mH_large h0 hr) (fun d => mul_nonneg (Nat.cast_nonneg _) (hr d)) hρ hlt ?_ N) ?_
    · intro d
      rw [mul_assoc (r d * ρ^d), div_mul_cancel₀ _ hden.ne', two_mul, pow_add]
      calc
        _ = r d * ρ^d * ((d:ℝ)*ρ^d) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (d_pow hρ hρ1 d) (mul_nonneg (hr d) (pow_nonneg hρ.le _))
    · rw [← sum_mul]
      have hN := hs.summable.sum_le_tsum (range N)
        (fun i _ => mul_nonneg (hr i) (pow_nonneg hρ.le _))
      rw [hs.tsum_eq] at hN
      exact mul_le_of_le_one_left (div_nonneg hρ.le hden.le) hN
  have hm : Summable (fun n : ℕ => (n:ℝ) * H r n * ρ^n) :=
    summable_of_sum_range_le (fun n => mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (H_nonneg h0 hr n)) (pow_nonneg hρ.le _)) hbound
  refine ⟨hm, lt_of_le_of_lt (le_of_tendsto hm.hasSum.tendsto_sum_nat (Eventually.of_forall hbound)) ?_⟩
  exact (div_lt_iff₀ hden).mpr (by linarith)

end Walsh.Otter
