import PermSpecified
namespace Q404
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ}
def rotated (P : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => P (σ j) i

theorem rotated_stochastic {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ doublyStochastic ℝ (Fin n)) (σ : Equiv.Perm (Fin n)) :
    rotated P σ ∈ doublyStochastic ℝ (Fin n) := by
  obtain ⟨hn, hr, hc⟩ := mem_doublyStochastic_iff_sum.mp hP
  refine mem_doublyStochastic_iff_sum.mpr ⟨fun i j => hn (σ j) i, ?_, ?_⟩
  · intro i
    exact (Equiv.sum_comp σ (fun j => P j i)).trans (hc i)
  · intro j
    exact hr (σ j)

theorem rotated_permanent (P : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) :
    (rotated P σ).permanent = P.permanent := by
  rw [← Matrix.permanent_transpose (rotated P σ), Matrix.permanent, Matrix.permanent]
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun τ => ∏ i, P (τ i) i)

theorem conditional_good_of_bad (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P ∈ doublyStochastic ℝ (Fin n)) (σ : Equiv.Perm (Fin n))
    (bad : Equiv.Perm (Fin n) → Prop)
    (hb : 4 * (∑ γ : Equiv.Perm (Fin n) with bad γ,
      (∏ i, rotated P σ i (γ i)) / (rotated P σ).permanent) ≤ 1) :
    3*P.permanent ≤ 4* ∑ τ : Equiv.Perm (Fin n) with ¬ bad (σ⁻¹ * τ), ∏ i, P (τ i) i := by
  have hpos := (Real.exp_pos _).trans_le (permanent_lower hP)
  rw [← sum_div, ← mul_div_assoc, rotated_permanent, div_le_iff₀ hpos, one_mul] at hb
  have heq : (∑ γ : Equiv.Perm (Fin n) with bad γ, ∏ i, rotated P σ i (γ i)) =
      ∑ τ : Equiv.Perm (Fin n) with bad (σ⁻¹ * τ), ∏ i, P (τ i) i := by
    rw [sum_filter, sum_filter]
    refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun γ => ?_
    simp only [show (Equiv.mulLeft σ) γ = σ * γ from rfl, inv_mul_cancel_left, rotated, Matrix.of_apply, Equiv.Perm.mul_apply]
  rw [heq] at hb
  have he := sum_filter_add_sum_filter_not (univ : Finset (Equiv.Perm (Fin n)))
    (fun τ => bad (σ⁻¹ * τ)) (fun τ => ∏ i, P (τ i) i)
  rw [← Matrix.permanent] at he
  linarith only [he, hb]
end
end Q404

