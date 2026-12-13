import Mathlib
namespace Q404
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem residual_bounds {D δ η s : ℝ}
    (hD : 0 < D) (hd : 0 < δ) (hd' : δ ≤ 1) (hη : 0 ≤ η)
    (hs : |s-D| ≤ δ*η*D) :
    ((1-η)*D ≤ s ∧ s ≤ (1+η)*D) ∧
    (δ*(1-η) ≤ 1-(1-δ)/D*s ∧ 1-(1-δ)/D*s ≤ δ*(1+η)) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hs
  have h₁ := mul_nonneg (sub_nonneg.mpr hd') (mul_nonneg hη hD.le)
  have h₂ := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hd')
  have h₃ := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hd')
  have h₄ : 0 ≤ δ*δ*η*D := by positivity
  constructor
  · constructor <;> linarith
  · constructor <;> field_simp <;> linarith

theorem flowDegree (A : ι → ι → ℝ) (D η : ℝ)
    (ha : ∀ i j, 0 ≤ A i j)
    (hr : ∀ i, (1-η)*D ≤ ∑ j, A i j)
    (hs : ∀ j, ∑ i, A i j ≤ (1+η)*D)
    (X Y : Finset ι) :
    D*(X.card-(Yᶜ.card : ℝ)-η*((X.card : ℝ)+Yᶜ.card)) ≤ ∑ i ∈ X, ∑ j ∈ Y, A i j := by
  have h₁ := sum_le_sum (s := X) (fun i _ => hr i)
  have h₂ := sum_le_sum (s := Yᶜ) (fun j _ =>
    (sum_le_univ_sum_of_nonneg (s := X) (fun i => ha i j)).trans (hs j))
  rw [sum_const, nsmul_eq_mul] at h₁ h₂
  rw [sum_comm] at h₂
  have h₃ : (∑ i ∈ X, ∑ j ∈ Y, A i j) + (∑ i ∈ X, ∑ j ∈ Yᶜ, A i j) =
      ∑ i ∈ X, ∑ j, A i j := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_add_sum_compl Y (A i)
  linarith

theorem residual_cut {δ η : ℝ} (b d : ι → ℝ)
    (hb : ∀ i, b i ≤ δ*(1+η)) (hd : ∀ j, δ*(1-η) ≤ d j)
    (X Y : Finset ι) :
    (∑ i ∈ X, b i) - (∑ j ∈ Yᶜ, d j) ≤
      δ*(X.card-(Yᶜ.card : ℝ)+η*((X.card : ℝ)+Yᶜ.card)) := by
  have h₁ := sum_le_sum (s := X) (fun i _ => hb i)
  have h₂ := sum_le_sum (s := Yᶜ) (fun j _ => hd j)
  rw [sum_const, nsmul_eq_mul] at h₁ h₂
  linarith

end Q404
