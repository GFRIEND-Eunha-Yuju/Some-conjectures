import Mathlib
open Finset Real
namespace Q404
variable {n k r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
  (hA : A ∈ doublyStochastic ℝ (Fin n)) (hr : 0 < r)
  (hcap : ∀ i j, A i j * (k+r : ℝ) ≤ 1)
  (t : Finset (Fin n)) (τ : Equiv.Perm (Fin n)) (ht : t.card ≤ k)
include hA hr hcap ht
theorem minor_rows (e : Fin (n - t.card) ≃ ↥(tᶜ)) :
    let s := fun i => ∑ j, A (e i) (τ (e j))
    (∀ i, 0 < s i) ∧ (∀ i j, A (e i) (τ (e j)) * r ≤ s i) ∧
    (∑ i, (s i - 1)) ≤ -(t.card : ℝ) + (k:ℝ)^2 / r := by
  classical
  obtain ⟨hp,hs,hc⟩ := mem_doublyStochastic_iff_sum.mp hA
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hkr : (0:ℝ) < k + (r:ℝ) := by positivity
  have hk : (t.card:ℝ) ≤ k := by exact_mod_cast ht
  let b := fun i => ∑ j ∈ t, A i (τ j)
  have hb (i) : b i * (k+r : ℝ) ≤ k := by
    unfold b
    rw [sum_mul]
    exact (sum_le_sum (fun j _ => hcap i (τ j))).trans (by simpa using hk)
  have he (f : Fin n → ℝ) : ∑ j, f (e j) = ∑ j ∈ tᶜ, f j := by
    rw [← Finset.sum_attach (tᶜ) f]
    exact Fintype.sum_equiv e _ _ (fun i => rfl)
  have heq (i) : (∑ j, A (e i) (τ (e j))) = 1 - b (e i) := by
    rw [he (fun j => A (e i) (τ j)),eq_sub_iff_add_eq,add_comm]
    exact (sum_add_sum_compl t (fun j => A (e i) (τ j))).trans ((Equiv.sum_comp τ _).trans (hs _))
  dsimp only
  simp_rw [heq]
  refine ⟨fun i => ?_,fun i j => ?_,?_⟩
  · apply sub_pos.mpr
    exact (mul_lt_mul_iff_left₀ hkr).mp (by linarith [hb (e i)])
  · apply (mul_le_mul_iff_left₀ hkr).mp
    nlinarith [mul_le_mul_of_nonneg_right (hcap (e i) (τ (e j))) hr'.le, hb (e i)]
  · have htot : ∑ i, b i = (t.card : ℝ) := by
      unfold b
      rw [sum_comm]
      simp [hc]
    have hsmall : (∑ i ∈ t, b i) ≤ (k:ℝ)^2 / r := by
      rw [le_div_iff₀ hr',sum_mul]
      apply (sum_le_sum (s := t) (g := fun _ => (k : ℝ)) (fun i _ => ?_)).trans
      · simp only [sum_const,nsmul_eq_mul,sq]
        gcongr
      · have hpos : 0 ≤ b i := sum_nonneg fun j _ => hp _ _
        nlinarith [hb i, mul_nonneg hpos (Nat.cast_nonneg (α := ℝ) k)]
    simp_rw [sub_right_comm (1:ℝ) _ 1,sub_self,zero_sub,sum_neg_distrib,he b]
    linarith [sum_add_sum_compl t b]
end Q404

