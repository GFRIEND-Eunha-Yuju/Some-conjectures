import Base405

namespace Bruckman
open Real

private lemma fact_bound (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * log n - n + 1 ≤ log n.factorial ∧
    log n.factorial ≤ (n : ℝ) * log n - n + 1 + log n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have h' : 0 < (n : ℝ) + 1 := by positivity
    have a := log_le_sub_one_of_pos (div_pos h' h)
    have b := log_le_sub_one_of_pos (div_pos h h')
    rw [log_div h'.ne' h.ne'] at a
    rw [log_div h.ne' h'.ne'] at b
    have u := (le_div_iff₀ h).mp (show log ((n : ℝ) + 1) - log n + 1 ≤
        ((n : ℝ)+1)/n by linarith)
    have v := (le_div_iff₀ h').mp (show log n - log ((n : ℝ) + 1) + 1 ≤
        (n : ℝ)/(n+1) by linarith)
    have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, log_mul h'.ne' hf.ne']
    constructor <;> linarith [ih.1, ih.2]

theorem entropy_error : ∃ A : ℝ, 0 ≤ A ∧ ∀ n k : ℕ, 1 ≤ k → k < n →
    |Real.log (n.choose k) - n * H ((k:ℝ)/n)| ≤ A * Real.log (n+1) := by
  refine ⟨4, by norm_num, ?_⟩
  intro n k hk hkn
  have hn : 1 ≤ n := by omega
  have hm : 1 ≤ n-k := by omega
  have x : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have y : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have z : 1 ≤ ((n-k:ℕ):ℝ) := by exact_mod_cast hm
  have xp : 0 < (n:ℝ) := by linarith
  have yp : 0 < (k:ℝ) := by linarith
  have zp : 0 < ((n-k:ℕ):ℝ) := by linarith
  have zm := Nat.cast_sub (R := ℝ) hkn.le
  have hh : (n:ℝ) * H ((k:ℝ)/n) = (n:ℝ)*log n - k*log k -
      ((n-k:ℕ):ℝ) * log (n-k:ℕ) := by
    have eq : 1 - (k:ℝ)/n = ((n-k:ℕ):ℝ)/n := by rw [zm, sub_div, div_self xp.ne']
    unfold H
    rw [eq, log_div yp.ne' xp.ne', log_div zp.ne' xp.ne']
    field_simp
    rw [zm]
    ring
  have hc : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn.le
  have hy : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hz : 0 < ((n-k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n-k)
  have he : (n.choose k:ℝ) * k.factorial * (n-k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn.le
  have hh' := congrArg Real.log he
  rw [log_mul (mul_pos hc hy).ne' hz.ne', log_mul hc.ne' hy.ne'] at hh'
  have lx := log_le_log xp (show (n:ℝ) ≤ n+1 by linarith)
  have ly := log_le_log yp (show (k:ℝ) ≤ n+1 by linarith)
  have lz := log_le_log zp (show ((n-k:ℕ):ℝ) ≤ n+1 by linarith)
  have lt := log_le_sub_one_of_pos (show (0:ℝ) < (2:ℝ)⁻¹ by norm_num)
  rw [log_inv] at lt
  have ll := log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ n+1 by linarith)
  obtain ⟨u,v⟩ := fact_bound n hn
  obtain ⟨w,t⟩ := fact_bound k hk
  obtain ⟨a,b⟩ := fact_bound (n-k) hm
  rw [hh, abs_le]
  constructor <;> linarith

end Bruckman

