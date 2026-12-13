import Mathlib
namespace Q404
open Finset
variable {ι : Type} [Fintype ι]

/-- Summing the centred squares over the entire graph avoids estimating
the reciprocal of each individual degree. -/
theorem square_prod (A P : ι → ι → ℝ) (D δ : ℝ)
    (ha : ∀ i j, A i j = 0 ∨ A i j = 1) (hD : 0 < D) (_hδ : 0 ≤ δ)
    (hm : ∑ i, ∑ j, A i j = Fintype.card ι * D)
    (hl : ∀ i j, (1-δ)/D*A i j ≤ P i j)
    (hu : ∀ i j, P i j ≤ (1+δ)/D*A i j)
    (hr : ∀ i, ∑ j, P i j = 1) :
    (∏ i, ∑ j, (P i j)^2) ≤ (D⁻¹)^Fintype.card ι * Real.exp (Fintype.card ι * δ^2) := by
  have he (i j : ι) : D^2 * (P i j)^2 ≤ 2*D * P i j - (1-δ^2) * A i j := by
    have hlo := hl i j
    have hhi := hu i j
    rcases ha i j with hz|ho
    · rw [hz, mul_zero] at hlo hhi
      rw [hz, le_antisymm hhi hlo]
      simp
    · rw [ho, mul_one] at hlo hhi
      rw [ho]
      have h₁ := (div_le_iff₀ hD).mp hlo
      have h₂ := (le_div_iff₀ hD).mp hhi
      linarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  have hsum (i : ι) : (∑ j, (P i j)^2) ≤
      D⁻¹ * Real.exp (1-(1-δ^2)/D*(∑ j, A i j)) := by
    have h := sum_le_sum (s := univ) (fun j _ => he i j)
    rw [← mul_sum, sum_sub_distrib, ← mul_sum, ← mul_sum, hr] at h
    rw [le_inv_mul_iff₀ hD]
    apply le_trans _ (Real.add_one_le_exp _)
    field_simp
    linarith
  apply (Finset.prod_le_prod₀ (s := univ) (fun i _ => sum_nonneg (s := univ) (fun j _ => sq_nonneg (P i j)))
    (fun i _ => hsum i)).trans
  rw [prod_mul_distrib, prod_const, card_univ, ← Real.exp_sum, sum_sub_distrib,
    sum_const, card_univ, nsmul_eq_mul, ← mul_sum, hm]
  apply le_of_eq
  congr 2
  field_simp
  ring




theorem square_cap (A P : ι → ι → ℝ) (D δ : ℝ)
    (ha : ∀ i j, A i j = 0 ∨ A i j = 1) (hD : 0 < D) (hδ : 0 ≤ δ)
    (hl : ∀ i j, (1-δ)/D*A i j ≤ P i j)
    (hu : ∀ i j, P i j ≤ (1+δ)/D*A i j)
    (hr : ∀ i, ∑ j, P i j = 1) (hδ' : δ ≤ 1/2)
    (r : ℕ) (hrD : 8*(r:ℝ) ≤ D) (i j : ι) :
    P i j ^ 2 * r ≤ ∑ k, P i k ^ 2 := by
  have hlo (k : ι) : 0 ≤ P i k := by
    apply le_trans _ (hl i k)
    exact mul_nonneg (div_nonneg (by linarith) hD.le) (by rcases ha i k with h|h <;> linarith)
  have he (k : ι) : (1-δ)/D * P i k ≤ P i k ^ 2 := by
    have h := hl i k
    rcases ha i k with hz|ho
    · have h' := hu i k
      rw [hz, mul_zero] at h'
      rw [le_antisymm h' (hlo k)]
      simp
    · rw [ho, mul_one] at h
      rw [sq]
      exact mul_le_mul_of_nonneg_right h (hlo k)
  have hsum := sum_le_sum (s := univ) fun k _ => he k
  rw [← mul_sum, hr, mul_one] at hsum
  have hup : P i j ≤ 2/D := by
    apply le_trans (hu i j)
    rcases ha i j with h|h
    · rw [h, mul_zero]; positivity
    · rw [h, mul_one]; exact div_le_div_of_nonneg_right (by linarith) hD.le
  apply le_trans _ hsum
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hlo j) hup 2) (Nat.cast_nonneg r))
  field_simp
  nlinarith
end Q404
