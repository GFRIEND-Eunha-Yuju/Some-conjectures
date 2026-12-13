import Flow
import WeightsSquare
import PermLower

namespace Q404
open Real Finset
theorem weights_ready {m k J r : ℕ} (A : Fin m → Fin m → ℝ) (c D δ : ℝ)
    (ha : ∀ i j, A i j = 0 ∨ A i j = 1) (hc : 0 < c) (hc' : c < 1/4)
    (hD : 0 < D) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hm : ∑ i, ∑ j, A i j = m * D)
    (hr : ∀ i, |(∑ j, A i j)-D| ≤ δ*(c/100)*D)
    (hs : ∀ j, |(∑ i, A i j)-D| ≤ δ*(c/100)*D)
    (hexp : ∀ X Y : Finset (Fin m), m ≤ X.card + Y.card →
      c*D*(min X.card Y.card : ℕ) ≤ ∑ i ∈ X, ∑ j ∈ Y, A i j)
    (hrp : 0 < r) (hrD : 8*(r:ℝ) ≤ D) (hkD : 8*(↑(k*J : ℕ):ℝ)≤D) :
    ∃ P : Matrix (Fin m) (Fin m) ℝ, P ∈ doublyStochastic ℝ (Fin m) ∧
      (∀ i j, 0 < P i j → A i j = 1) ∧
      (∀ i j, P i j * ((↑(k*J : ℕ):ℝ)+r) ≤ 1) ∧ (∀ i j, P i j ≤ 2/D) ∧
      exp (-(m:ℝ)) ≤ P.permanent ∧
      (P.map fun x => x^2).permanent ≤
      exp (-(m:ℝ) * (log D + 1) + (m * δ^2 + m * (1 + log r)/r)) := by
  have ha0 : ∀ i j, 0 ≤ A i j := by
    intro i j
    rcases ha i j with h|h <;> simp [h]
  obtain ⟨P,hl,hu,hrow,hcol⟩ := near_uniform A c D δ ha0 hc hc' hD hδ
    (by linarith) hr hs (by simpa using hexp)
  have hp : ∀ i j, 0 ≤ P i j := fun i j =>
    le_trans (mul_nonneg (div_nonneg (by linarith) hD.le) (ha0 i j)) (hl i j)
  have hds : Matrix.of P ∈ doublyStochastic ℝ (Fin m) :=
    mem_doublyStochastic_iff_sum.mpr ⟨hp,hrow,hcol⟩
  have hb : ∀ i j, P i j ≤ 2/D := by
    intro i j
    apply le_trans (hu i j)
    rcases ha i j with h|h
    · rw [h,mul_zero]; positivity
    · rw [h,mul_one]; exact div_le_div_of_nonneg_right (by linarith) hD.le
  refine ⟨Matrix.of P,hds,?_,?_,hb,permanent_lower hds,
    square_permanent A P D δ ha hD hδ.le hm hl hu hrow hδ' hrp hrD⟩
  · intro i j hij
    exact (ha i j).resolve_left fun he => by
      have h := hu i j
      rw [he,mul_zero] at h
      exact (not_lt.mpr h) hij
  · intro i j
    apply le_trans (mul_le_mul_of_nonneg_right (hb i j) (by positivity))
    rw [div_mul_eq_mul_div, div_le_iff₀ hD]
    linarith
end Q404
