import UpperBulkUniform
open Filter Real Finset
namespace Q404

lemma cut_size : ∀ᶠ N : ℕ in atTop, reserve N ≤ N/2 ∧
    2*(reserve N:ℝ) ≤ (2*(N/2):ℕ)/(20*Real.log (2*(N/2):ℕ)) ∧
    (∀ i : Fin (bulk N), |(∑ j, (adj N i j:ℝ))-(N:ℝ)/log N| ≤
      (2*(N/2):ℕ)/(20*Real.log (2*(N/2):ℕ))) ∧
    1/100*avg N ≤ (2*(N/2):ℕ)/(40*Real.log (2*(N/2):ℕ)) := by
  obtain ⟨C,hC,hrow⟩ := rows_near
  filter_upwards [bulk_pos, reserve_size, hrow, log_large 200, log_large (40*C),
    eventually_ge_atTop (4:ℕ)] with N hbulk hr hw hl hL hn
  let m := 2*(N/2)
  have hm : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by unfold m; omega)
  have hn' : (N:ℝ) ≤ 2*m := by exact_mod_cast (show N ≤ 2*m by unfold m; omega)
  have hlm : log m ≤ log N := log_le_log (by linarith) (by exact_mod_cast (show m ≤ N by unfold m; omega))
  have hmp := Real.log_pos hm
  have hnp : 0 < log N := by linarith
  have aux : (N:ℝ)/(40*log N) ≤ (m:ℝ)/(20*log m) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith [mul_le_mul_of_nonneg_left hlm (Nat.cast_nonneg N),
      mul_le_mul_of_nonneg_right hn' hnp.le]
  have hh : C*((N:ℝ)/log N^2) ≤ (N:ℝ)/(40*log N) := by
    have hp : 0 < (N:ℝ) := by positivity
    field_simp
    linarith
  refine ⟨by unfold bulk at hbulk; omega, le_trans ?_ aux, fun i => ((hw i).trans hh).trans aux, ?_⟩
  · have hp : 0 < (N:ℝ) := by positivity
    have h4 : (N:ℝ)/log N^4 ≤ N/log N^2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
    have hf : 4*((N:ℝ)/log N^2) ≤ (N:ℝ)/(40*log N) := by
      field_simp
      linarith
    linarith
  · have hu : ∀ i : Fin (bulk N), (∑ j, (adj N i j:ℝ)) ≤ (N:ℝ)/log N + (N:ℝ)/(40*log N) := by
      intro i
      linarith [(abs_le.mp (hw i)).2]
    have hs := sum_le_sum (s:=univ) (fun i _ => hu i)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
    have ha : avg N ≤ (N:ℝ)/log N + (N:ℝ)/(40*log N) := by
      unfold avg
      rw [div_le_iff₀ (by positivity : 0 < (bulk N:ℝ)), mul_comm]
      exact hs
    change _ ≤ (m:ℝ)/(40*log m)
    rw [show (m:ℝ)/(40*log m) = (m:ℝ)/(20*log m)/2 by ring]
    rw [show (N:ℝ)/(40*log N) = (N:ℝ)/log N/40 by ring] at ha aux
    linarith [show 0 ≤ (N:ℝ)/log N by positivity]

end Q404
