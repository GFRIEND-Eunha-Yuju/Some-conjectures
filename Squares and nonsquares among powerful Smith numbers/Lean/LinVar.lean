import Mathlib

namespace Smith
open Finset

private theorem lin_var_row {J K : ℕ} (hj : 0 < J) (hk : 0 < K)
    (f : ℕ → ℕ) (hf : ∀ j, f j < K) :
    (∑ t ∈ range K, (((∑ j ∈ range J, if f j = t then (1 : ℝ) else 0) / J) - 1/K)^2) =
    (∑ j ∈ range J, ∑ k ∈ range J, if f j = f k then (1 : ℝ) else 0) / (J : ℝ)^2 - 1/K := by
  let g (t : ℕ) := ∑ j ∈ range J, if f j = t then (1 : ℝ) else 0
  have hsum : ∑ t ∈ range K, g t = (J : ℝ) := by
    unfold g
    rw [sum_comm]
    simp [hf]
  have hsquare : ∑ t ∈ range K, (g t)^2 =
      ∑ j ∈ range J, ∑ k ∈ range J, if f j = f k then (1 : ℝ) else 0 := by
    unfold g
    simp only [sq, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    simp [hf, eq_comm]
  change (∑ t ∈ range K, (g t / J - 1/K)^2) = _
  simp only [sub_sq, div_pow, sum_add_distrib, sum_sub_distrib, ← sum_div,
    ← sum_mul, ← mul_sum, hsum, hsquare, sum_const, card_range, nsmul_eq_mul]
  have hJ : (J : ℝ) ≠ 0 := by positivity
  have hK : (K : ℝ) ≠ 0 := by positivity
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem lin_var {J K N U : ℕ} {E : ℝ} (hj : 0<J) (hk : 0<K) (hn : 0<N)
    (hu : 0<U) (he : 0≤E) (z : ℕ → ℕ → ℕ → ℕ) (hz : ∀ m r j, z m r j < K)
    (hc : ∀ j k : ℕ, j<k → k<J → (∑ m ∈ range N, ∑ r ∈ range U,
      if z m r j=z m r k then (1 : ℝ) else 0) ≤ (N:ℝ) * U * (1/(K:ℝ)+E)) :
    (∑ m ∈ range N, ∑ r ∈ range U, ∑ t ∈ range K,
      (((∑ j ∈ range J, if z m r j=t then (1:ℝ) else 0) / J)-1/K)^2) ≤
      (N:ℝ)*U*(1/(J:ℝ)+E) := by
  let F (j k m r : ℕ) := if z m r j = z m r k then (1 : ℝ) else 0
  let A := (N : ℝ) * U * (1/(K:ℝ)+E)
  have hpair (j k : ℕ) (hj' : j < J) (hk' : k < J) :
      (∑ m ∈ range N, ∑ r ∈ range U, F j k m r) ≤ A + if j=k then (N:ℝ)*U else 0 := by
    rcases lt_trichotomy j k with h|h|h
    · rw [ite_eq_right h.ne, add_zero]
      exact hc j k h hk'
    · subst k
      have ha : 0 ≤ A := by unfold A; positivity
      simp [F, ha]
    · rw [ite_eq_right h.ne', add_zero]
      simpa only [F, eq_comm] using hc k j h hj'
  have htotal : (∑ m ∈ range N, ∑ r ∈ range U, ∑ j ∈ range J, ∑ k ∈ range J,
      F j k m r) ≤ (J:ℝ)*(J*A + N*U) := by
    calc
      _ = ∑ j ∈ range J, ∑ k ∈ range J, ∑ m ∈ range N, ∑ r ∈ range U, F j k m r := by
        have swap {I D E : ℕ} (g : ℕ → ℕ → ℕ → ℝ) :
            (∑ i ∈ range I, ∑ d ∈ range D, ∑ e ∈ range E, g i d e) =
            ∑ e ∈ range E, ∑ i ∈ range I, ∑ d ∈ range D, g i d e := by
          rw [sum_comm (s := range E)]
          exact sum_congr rfl fun i _ => sum_comm
        rw [swap (fun m r j => ∑ k ∈ range J, F j k m r)]
        exact sum_congr rfl fun j _ => swap (fun m r k => F j k m r)


      _ ≤ ∑ j ∈ range J, ∑ k ∈ range J, (A + if j=k then (N:ℝ)*U else 0) :=
        sum_le_sum fun j h1 => sum_le_sum fun k h2 => hpair j k (mem_range.mp h1) (mem_range.mp h2)
      _ = _ := by
        trans ∑ _j ∈ range J, ((J:ℝ)*A + (N:ℝ)*U)
        · refine sum_congr rfl fun j h => ?_
          simp [sum_add_distrib, mem_range.mp h]
        · simp [mul_add]
  simp_rw [lin_var_row hj hk (z _ _) (hz _ _)]
  simp only [sum_sub_distrib, ← sum_div, sum_const, card_range, nsmul_eq_mul]
  apply le_trans (sub_le_sub (div_le_div_of_nonneg_right htotal (sq_nonneg (J : ℝ))) (le_refl _))
  unfold A
  have hJ : (J : ℝ) ≠ 0 := by positivity
  have hK : (K : ℝ) ≠ 0 := by positivity
  apply le_of_eq
  field_simp
  <;> ring

end Smith
