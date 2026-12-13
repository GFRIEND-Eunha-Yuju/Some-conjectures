import PairRotation
import Cycles
namespace Q404
open Finset
open scoped Classical
set_option maxHeartbeats 800000 in
theorem conditional_good {n k J r : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P ∈ doublyStochastic ℝ (Fin n))
    (hr : 0 < r) (hm : k*J+r ≤ n)
    (hcap : ∀ i j, P i j * ((↑(k*J : ℕ):ℝ)+r) ≤ 1)
    {b : ℝ} (hmax : ∀ i j, P i j ≤ b)
    (hnum : 4 * (Real.exp (((↑(k*J : ℕ):ℝ)^2+n*(1+Real.log r))/r) *
      ((J:ℝ) * (n*b)) ^ k) ≤ k.factorial) (σ : Equiv.Perm (Fin n)) :
    3*P.permanent ≤ 4* ∑ τ : Equiv.Perm (Fin n) with ¬ ShortPacked (σ⁻¹ * τ) J k,
      ∏ i, P (τ i) i := by
  apply conditional_good_of_bad P hP σ (fun γ => ShortPacked γ J k)
  have hR := rotated_stochastic hP σ
  obtain ⟨hn, hs, _⟩ := mem_doublyStochastic_iff_sum.mp hR
  have hpos := (Real.exp_pos _).trans_le (permanent_lower hR)
  have hbound := shortPacked_bound (J := J) (k := k) univ
    (fun γ => (∏ i, rotated P σ i (γ i)) / (rotated P σ).permanent)
    (fun γ => div_nonneg (prod_nonneg fun i _ => hn i (γ i)) hpos.le)
    (Real.exp_pos (((↑(k*J : ℕ):ℝ)^2+n*(1+Real.log r))/r)).le
    (rotated P σ) hn hs (fun i j => hmax (σ j) i)
    (by
      intro t τ ht
      have h := specified_le _ hR hr hm (fun i j => hcap (σ j) i) t τ ht
      refine le_trans (le_of_eq ?_) h
      exact sum_congr (by ext; simp) (fun _ _ => rfl))
  rw [Fintype.card_fin] at hbound
  have hk : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  apply le_of_mul_le_mul_left _ hk
  rw [mul_one, mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hbound (by norm_num : (0:ℝ) ≤ 4)).trans hnum

#print axioms conditional_good
end Q404

