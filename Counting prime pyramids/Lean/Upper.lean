import UpperPerm
import UpperShift
import DegreeBase

namespace Guy
open Finset Real

private theorem opt_sum {n : ℕ} (i : Fin n) : (∑ j, opts i j) ≤ deg i + 1 := by
  let s := univ.filter (fun j : Fin n => j.val = 0 ∨ Nat.Prime (i.val+j.val+2))
  have hs : (∑ j, opts i j) = s.card := by simp [opts,s]
  rw [hs]
  let z : Fin n := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  apply le_trans _ (Finset.card_insert_le z (univ.filter (fun j : Fin n => Nat.Prime (i.val+j.val+2))))
  apply card_le_card
  intro j hj
  rcases (mem_filter.mp hj).2 with h|h
  · exact mem_insert.mpr (.inl (Fin.ext h))
  · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _,h⟩))

theorem upper_shift (n : ℕ) (hn : 0 < n) :
    log (A n : ℝ) ≤ n * (log (D n + 1 + 4 * (Real.sqrt n + 1)) - 1) := by
  classical
  let : NeZero n := ⟨hn.ne'⟩
  let t := 4 * (Real.sqrt n + 1)
  let x := D n + 1 + t
  have hnn : 0 < (n:ℝ) := by positivity
  have hd : 0 ≤ D n := by unfold D; positivity
  have ht : 0 < t := by unfold t; positivity
  have hx : 0 < x := by unfold x; positivity
  by_cases ha : A n = 0
  · rw [ha,Nat.cast_zero,log_zero]
    apply mul_nonneg hnn.le
    apply sub_nonneg.mpr
    have h : log (1/2) ≤ 1/2-1 := log_le_sub_one_of_pos (by norm_num)
    rw [log_div (by norm_num) (by norm_num),log_one] at h
    have h2 : (2:ℝ)^2 ≤ x := by unfold x t; linarith [Real.sqrt_nonneg (n:ℝ)]
    have h3 := log_le_log (by norm_num) h2
    rw [log_pow] at h3
    norm_num at h3
    change 1 ≤ log x
    linarith
  have hpos : (0:ℝ) < A n := by positivity
  have hc : (A n : ℝ) ≤ (Bregman.adm (@opts n)).card := by exact_mod_cast count_le_adm n
  apply le_trans (log_le_log hpos hc)
  apply le_trans (le_of_mul_le_mul_left
    (Bregman.log_bound (@opts n) (by intros; unfold opts; split <;> omega)) (hpos.trans_le hc))
  calc
    _ ≤ ∑ i : Fin n, (log x - 1 + ((deg i : ℝ) - D n)/x) := by
      refine sum_le_sum fun i _ => ?_
      let d := ∑ j, opts i j
      have dp : 0 < d := by
        apply lt_of_lt_of_le _ (single_le_sum (f:=fun j => opts i j) (by intros; omega) (mem_univ (0 : Fin n)))
        simp [opts]
      have dn : d ≤ n := by
        calc
          d ≤ ∑ _ : Fin n, 1 := sum_le_sum fun j _ => by unfold opts; split <;> omega
          _ = n := by simp
      apply le_trans (fac_shift dn dp)
      have hu : (d:ℝ) ≤ deg i + (1:ℝ) := by exact_mod_cast opt_sum i
      have hm : (d:ℝ)+t ≤ deg i + 1 + t := by linarith
      apply le_trans (sub_le_sub_right (log_le_log (by positivity) hm) 1)
      have h := log_le_sub_one_of_pos (show 0 < ((deg i : ℝ)+1+t)/x by positivity)
      rw [log_div (by positivity) hx.ne'] at h
      have e : ((deg i : ℝ)+1+t)/x-1 = ((deg i:ℝ)-D n)/x := by
        field_simp
        unfold x
        ring
      rw [e] at h
      linarith
    _ = _ := by
      rw [sum_add_distrib, ← sum_div, sum_const, sum_sub_distrib, sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
      have eq : (n:ℝ) * D n = ∑ i : Fin n, (deg i:ℝ) := by
        unfold D
        field_simp
      rw [eq,sub_self,zero_div,add_zero]
end Guy

