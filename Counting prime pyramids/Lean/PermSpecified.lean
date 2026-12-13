import PermLower
import PermRows
import PermMinor
import Weights
open Finset Real
namespace Q404

theorem specified_le {n k r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A ∈ doublyStochastic ℝ (Fin n)) (hr : 0 < r) (hm : k+r ≤ n)
    (hcap : ∀ i j, A i j * (k+r : ℝ) ≤ 1)
    (t : Finset (Fin n)) (τ : Equiv.Perm (Fin n)) (ht : t.card ≤ k) :
    (∑ σ : Equiv.Perm (Fin n) with ∀ i ∈ t, σ i = τ i,
      (∏ i, A i (σ i)) / A.permanent) ≤
      Real.exp (((k:ℝ)^2+n*(1+Real.log r))/r) * ∏ i ∈ t, A i (τ i) := by
  classical
  let e : Fin (n-t.card) ≃ ↥(tᶜ) := Fintype.equivOfCardEq (by simp)
  let s := fun i => ∑ j, A (e i) (τ (e j))
  let W := Matrix.of fun i j => A (e i) (τ (e j))
  obtain ⟨hs,hc,hsum⟩ := minor_rows A hA hr hcap t τ ht e
  have hp := (mem_doublyStochastic_iff_sum.mp hA).1
  have hw := weighted_permanent_le W s hr (by omega) hs (fun i j => hp _ _) (fun i => rfl) hc
  have hexp : (∏ i, s i) ≤ exp (∑ i, (s i - 1)) := by
    rw [← Real.log_le_iff_le_exp (prod_pos fun i _ => hs i),Real.log_prod (fun i _ => (hs i).ne')]
    exact sum_le_sum fun i _ => Real.log_le_sub_one_of_pos (hs i)
  have hl := permanent_lower hA
  rw [← Finset.sum_div,div_le_iff₀ ((Real.exp_pos _).trans_le hl),mul_comm (exp _), mul_assoc]
  refine (minor_bound A hp t τ e).trans (mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ => hp _ _))
  refine hw.trans ((mul_le_mul_of_nonneg_right hexp (exp_pos _).le).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (exp_pos _).le)
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp,Nat.cast_sub (show t.card ≤ n by omega)]
  change (∑ i, (s i - 1)) ≤ _ at hsum
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hlog : 0 ≤ log (r:ℝ) := Real.log_nonneg (by exact_mod_cast hr)
  apply le_trans (add_le_add_left hsum _)
  field_simp
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) t.card) hlog]
#print axioms specified_le
end Q404


