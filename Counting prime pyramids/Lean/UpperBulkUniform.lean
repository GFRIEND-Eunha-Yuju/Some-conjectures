import UpperBulkDegree

namespace Q404
open Real Finset Filter Asymptotics

theorem avg_le (n : ℕ) : avg n ≤ n := by
  unfold avg
  by_cases h : bulk n = 0
  · rw [show (bulk n:ℝ) = 0 by exact_mod_cast h,div_zero]; positivity
  apply (div_le_iff₀ (by positivity : 0 < (bulk n:ℝ))).mpr
  have hn : (bulk n:ℝ) ≤ n := by exact_mod_cast (show bulk n ≤ n by unfold bulk; omega)
  have he : ∀ i : Fin (bulk n), (∑ j, (adj n i j:ℝ)) ≤ (n:ℝ) := by
    intro i
    refine le_trans (sum_le_sum (g:=fun _ => (1:ℝ)) (fun j _ => ?_)) ?_
    · unfold adj
      split <;> simp
    · simpa using hn
  simpa [mul_comm] using (sum_le_sum (s:=univ) (fun i _ => he i))

private lemma near_mean (n : ℕ) (C : ℝ) (hn : 0 < bulk n)
    (h : ∀ i : Fin (bulk n), |(∑ j, (adj n i j : ℝ)) - (n:ℝ)/log n| ≤ C * ((n:ℝ)/log n^2)) :
    |avg n - (n:ℝ)/log n| ≤ C * ((n:ℝ)/log n^2) := by
  have hm : 0 < (bulk n:ℝ) := by positivity
  have hh := (abs_sum_le_sum_abs (fun i : Fin (bulk n) => (∑ j, (adj n i j : ℝ)) - (n:ℝ)/log n) univ).trans
    (sum_le_sum (fun i _ => h i))
  rw [sum_sub_distrib,sum_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_left _ hm
  rw [show (bulk n:ℝ) * |avg n - (n:ℝ)/log n| = |(bulk n:ℝ) * (avg n - (n:ℝ)/log n)| by rw [abs_mul,abs_of_pos hm],
      mul_sub, avg, mul_div_cancel₀ _ hm.ne']
  exact hh

theorem avg_large : ∀ᶠ n : ℕ in atTop, (n:ℝ)/(2*Real.log n) < avg n := by
  obtain ⟨C,hc,h⟩ := rows_near
  filter_upwards [h,bulk_pos,log_large (2*C+1),eventually_gt_atTop (0:ℕ)] with n hd hm hl hn
  have hh := (abs_le.mp (near_mean n C hm hd)).1
  have hp : 0 < log n := by linarith
  have hu : C*((n:ℝ)/log n^2) < (n:ℝ)/(2*log n) := by
    field_simp
    linarith
  rw [show (n:ℝ)/(2*log n) = n/log n/2 by ring] at hu ⊢
  linarith

theorem avg_uniform (c : ℝ) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ i : Fin (bulk n),
      |(∑ j, (adj n i j : ℝ)) - avg n| ≤ K / Real.log n * (c/100) * avg n ∧
      |(∑ j, (adj n j i : ℝ)) - avg n| ≤ K / Real.log n * (c/100) * avg n := by
  obtain ⟨C,hc',h⟩ := rows_near
  refine ⟨400*C/c, by positivity, ?_⟩
  filter_upwards [h,bulk_pos,avg_large,log_large 1] with n hd hm hl hh
  have hp : 0 < log n := by linarith
  intro i
  have hu : |(∑ j, (adj n i j : ℝ)) - avg n| ≤ 400*C/c/log n * (c/100)*avg n := by
    apply le_trans (abs_sub_le _ ((n:ℝ)/log n) _)
    rw [abs_sub_comm ((n:ℝ)/log n)]
    apply (add_le_add (hd i) (near_mean n C hm hd)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hl.le (show 0 ≤ 400*C/c/log n*(c/100) by positivity))
    apply le_of_eq
    field_simp
    ring
  refine ⟨hu,?_⟩
  simpa only [adj_symm n i] using hu
end Q404

