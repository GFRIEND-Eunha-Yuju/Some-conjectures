import Weights
import FlowSquare

namespace Q404
open Finset Real

theorem square_permanent {m r : ℕ} (A P : Fin m → Fin m → ℝ) (D δ : ℝ)
    (ha : ∀ i j, A i j = 0 ∨ A i j = 1) (hD : 0 < D) (hδ : 0 ≤ δ)
    (hm : ∑ i, ∑ j, A i j = m * D)
    (hl : ∀ i j, (1-δ)/D*A i j ≤ P i j)
    (hu : ∀ i j, P i j ≤ (1+δ)/D*A i j)
    (hr : ∀ i, ∑ j, P i j = 1)
    (hδ' : δ ≤ 1/2) (hrp : 0 < r) (hrD : 8*(r:ℝ) ≤ D) :
    (Matrix.of fun i j => (P i j)^2).permanent ≤
    Real.exp (-(m : ℝ) * (Real.log D + 1) + (m * δ^2 + m * (1 + Real.log r)/r)) := by
  by_cases hzero : m = 0
  · subst m
    simp [Matrix.permanent_isEmpty]
  have hrm : r ≤ m := by
    have he : (m:ℝ) * D ≤ m * (m : ℝ) := by
      rw [← hm]
      simpa using (sum_le_sum (s := univ) fun i _ =>
        sum_le_sum (s := univ) fun j _ => (show A i j ≤ (1:ℝ) by rcases ha i j with h|h <;> simp [h]))
    have hm0 : 0 < m := Nat.pos_of_ne_zero hzero
    have := le_of_mul_le_mul_left he (show (0:ℝ) < m by exact_mod_cast hm0)
    exact_mod_cast (show (r:ℝ) ≤ m by linarith)
  have hs (i : Fin m) : 0 < ∑ j, (P i j)^2 := by
    have h : ∃ j, P i j ≠ 0 := by
      by_contra! hz
      simpa [hz] using hr i
    obtain ⟨j,hj⟩ := h
    exact sum_pos' (fun k _ => sq_nonneg _) ⟨j,mem_univ _,sq_pos_of_ne_zero hj⟩
  have hb := weighted_permanent_le (Matrix.of fun i j => (P i j)^2)
    (fun i => ∑ j, (P i j)^2) hrp hrm hs (by simp only [Matrix.of_apply]; exact fun i j => sq_nonneg (P i j)) (by simp)
    (by simp only [Matrix.of_apply]; exact square_cap A P D δ ha hD hδ hl hu hr hδ' r hrD)
  have hprod := square_prod A P D δ ha hD hδ (by simpa using hm) hl hu hr
  simp only [Fintype.card_fin] at hprod
  refine hb.trans ((mul_le_mul_of_nonneg_right hprod (exp_pos _).le).trans ?_)
  rw [show D⁻¹ ^ m = exp (-(m:ℝ) * log D) by
    rw [neg_mul,exp_neg,exp_nat_mul,exp_log hD,inv_pow],← exp_add,← exp_add]
  exact le_of_eq (congrArg exp (by ring))
end Q404
