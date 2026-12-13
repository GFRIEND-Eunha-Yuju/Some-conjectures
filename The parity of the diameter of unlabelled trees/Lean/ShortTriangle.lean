import ShortDefs

namespace Walsh
open Finset

lemma short_triangle (N : ℕ) (A B : ℕ → ℝ) (ha : ∀ n, 0 ≤ A n) (hb : ∀ k, 0 ≤ B k) :
    (∑ n ∈ range N, ∑ k ∈ range n, A (n-k) * B k) ≤
      (∑ n ∈ range (N+1), A n) * ∑ k ∈ range N, B k := by
  calc
    _ = ∑ n ∈ range N, ∑ k ∈ range N, if k < n then A (n-k) * B k else 0 := by
      refine sum_congr rfl fun n hn => ?_
      rw [← sum_filter]
      have he : (range N).filter (· < n) = range n := by
        ext i
        simp only [mem_filter, mem_range] at *
        omega
      rw [he]
    _ ≤ _ := by
      rw [sum_comm, Finset.mul_sum]
      refine sum_le_sum fun k _ => ?_
      rw [← sum_filter, ← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (hb k)
      let t := (range N).filter fun n => k < n
      have hi : Set.InjOn (fun n : ℕ => n-k) (↑t : Set ℕ) := by
        intro i hi j hj he
        simp only [t, mem_coe, mem_filter, mem_range] at *
        omega
      rw [← sum_image hi]
      apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => ha i)
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      simp only [t, mem_filter, mem_range] at *
      omega

lemma short_deriv_aux (N : ℕ) (f g : ℕ → ℝ) {x : ℝ} (hx : 0 ≤ x)
    (hf : ∀ n, 0 ≤ f n) (hg : ∀ k, 0 ≤ g k)
    (recf : ∀ n : ℕ, (n:ℝ) * f (n+1) = ∑ k ∈ range n, f (n-k) * g k) :
    D N f x ≤ S N f x * (1 + ∑ k ∈ range (N-1), g k * x^(k+1)) := by
  cases N with
  | zero => simp [D,S]
  | succ N =>
    let A := fun n : ℕ => f n * x^n
    let B := fun k : ℕ => g k * x^(k+1)
    have he : D (N+1) f x - S (N+1) f x ≤ ∑ n ∈ range N, ∑ k ∈ range n, A (n-k) * B k := by
      unfold D S
      rw [← sum_sub_distrib, sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, pow_zero, mul_one, zero_sub]
      refine le_trans (add_le_of_nonpos_right (neg_nonpos.mpr (hf 0))) ?_
      refine sum_le_sum fun n _ => le_of_eq ?_
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_mul, add_sub_cancel_right, recf, sum_mul]
      refine sum_congr rfl fun k hk => ?_
      have h : x^(n+1) = x^(n-k) * x^(k+1) := by
        rw [← pow_add, show n-k+(k+1) = n+1 by have := mem_range.mp hk; omega]
      rw [h]
      dsimp [A,B]
      ring
    have ht := short_triangle N A B (fun n => mul_nonneg (hf n) (pow_nonneg hx _))
      (fun k => mul_nonneg (hg k) (pow_nonneg hx _))
    rw [Nat.succ_sub_one, mul_add, mul_one, add_comm (S _ _ _)]
    exact sub_le_iff_le_add.mp (he.trans ht)

end Walsh


