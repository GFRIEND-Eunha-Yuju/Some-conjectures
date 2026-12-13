import Mathlib

namespace Smith
open Finset

private theorem norm_sum_range (N : ℕ) (f : ℕ → ℂ) (C : ℝ)
    (hf : ∀ m < N, ‖f m‖ ≤ C) : ‖∑ m ∈ range N, f m‖ ≤ (N:ℝ)*C := by
  calc
    _ ≤ ∑ m ∈ range N, ‖f m‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ range N, C := sum_le_sum (fun m hm => hf m (mem_range.mp hm))
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

theorem joint_norm (N : ℕ) (f : ℕ → ℂ) (C : ℝ) (h : 0<N) (hf : ∀ m < N, ‖f m‖ ≤ C) :
    ‖((N:ℂ)⁻¹ * ∑ m ∈ Finset.range N, f m)‖ ≤ C := by
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left (norm_sum_range N f C hf)
    (inv_nonneg.mpr (Nat.cast_nonneg N))).trans_eq
    (inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr h.ne') C)

private theorem one_shift (N k : ℕ) (f : ℕ → ℂ) (hf : ∀ m, ‖f m‖ ≤ 1) :
    ‖(∑ m ∈ range N, f m) - ∑ m ∈ range N, f (m+k)‖ ≤ 2*(k:ℝ) := by
  have eq : (∑ m ∈ range N, f m) + (∑ i ∈ range k, f (N+i)) =
      (∑ i ∈ range k, f i) + (∑ m ∈ range N, f (m+k)) := by
    simp_rw [Nat.add_comm _ k]
    rw [← sum_range_add, ← sum_range_add, Nat.add_comm N k]
  have diff : (∑ m ∈ range N, f m) - (∑ m ∈ range N, f (m+k)) =
      (∑ i ∈ range k, f i) - (∑ i ∈ range k, f (N+i)) := by
    linear_combination eq
  rw [diff]
  refine (norm_sub_le ..).trans ?_
  have left := norm_sum_range k f 1 (fun i _ => hf i)
  have right := norm_sum_range k (fun i => f (N+i)) 1 (fun i _ => hf (N+i))
  linarith

theorem joint_shift (N J B : ℕ) (hn : 0<N) (hj : 0<J)
    (f : ℕ → ℂ) (hf : ∀ m, ‖f m‖ ≤ 1) :
    ‖((N:ℂ)⁻¹ * ∑ m ∈ Finset.range N, f m) -
      ((N:ℂ)⁻¹ * ∑ m ∈ Finset.range N, (J:ℂ)⁻¹ * ∑ j ∈ Finset.range J, f (m+B*j))‖
      ≤ 2*(B:ℝ)*J/N := by
  have hj' : (J : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  let d := fun j => (∑ m ∈ range N, f m) - (∑ m ∈ range N, f (m+B*j))
  have h : ‖((J:ℂ)⁻¹ * ∑ j ∈ range J, d j)‖ ≤ 2*(B:ℝ)*J := by
    apply joint_norm J d _ hj
    intro j hjj
    refine (one_shift N (B*j) f hf).trans ?_
    rw [Nat.cast_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hjj.le) (by positivity)
  have eq : (J:ℂ)⁻¹ * (∑ j ∈ range J, d j) = (∑ m ∈ range N, f m) -
      (∑ m ∈ range N, (J:ℂ)⁻¹ * ∑ j ∈ range J, f (m+B*j)) := by
    unfold d
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_sub,
      inv_mul_cancel_left₀ hj', sum_comm, ← mul_sum]
  rw [← mul_sub, ← eq, norm_mul, norm_inv, Complex.norm_natCast,
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end Smith

