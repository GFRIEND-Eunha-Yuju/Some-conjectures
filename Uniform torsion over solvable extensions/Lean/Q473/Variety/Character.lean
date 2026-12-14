import Mathlib

/-! Characters of a circle via the Fourier coefficient of a nonzero mode. -/
noncomputable section
open MeasureTheory AddCircle
namespace Q473.Variety

private theorem nonzero_fourier (f : C(AddCircle (1 : ℝ), ℂ)) (hf : f 0 = 1) :
    ∃ n : ℤ, fourierCoeff f n ≠ 0 := by
  by_contra! h
  have hz : fourierCoeff f = 0 := funext h
  have hs : Summable (fourierCoeff f) := by rw [hz]; exact summable_zero
  have hsum := has_pointwise_sum_fourier_series_of_summable (f := f) hs 0
  simp only [h, zero_smul, hf] at hsum
  exact one_ne_zero (hsum.unique hasSum_zero)

private theorem character_integral (g : AddCircle (1 : ℝ) → ℂ)
    (hg : ∀ x y, g (x + y) = g x * g y)
    (hne : (∫ t, g t ∂haarAddCircle) ≠ 0) (x : AddCircle (1 : ℝ)) : g x = 1 := by
  have he := integral_add_left_eq_self (μ := haarAddCircle) g x
  simp_rw [hg] at he
  rw [integral_const_mul] at he
  exact mul_right_cancel₀ hne (he.trans (one_mul _).symm)

theorem circle_character (f : Additive Circle →+ Additive Circle) (hf : Continuous f) :
    ∃ n : ℤ, ∀ x, f x = n • x := by
  let F : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨fun x => ((f (Additive.ofMul (toCircle x))).toMul : ℂ),
      (show Continuous (fun z : Circle => (z : ℂ)) from continuous_subtype_val).comp
        (show Continuous (fun x : AddCircle (1 : ℝ) =>
          (f (Additive.ofMul (toCircle x))).toMul) from
            hf.comp (show Continuous (fun x : AddCircle (1 : ℝ) =>
              Additive.ofMul (toCircle x)) from continuous_toCircle))⟩
  have Fzero : F 0 = 1 := by
    change ((f (Additive.ofMul (toCircle (0 : AddCircle (1 : ℝ))))).toMul : ℂ) = 1
    rw [toCircle_zero]
    change ((f 0).toMul : ℂ) = 1
    rw [map_zero]
    rfl
  have Fadd : ∀ x y, F (x + y) = F x * F y := by
    intro x y
    change ((f (Additive.ofMul (toCircle (x+y)))).toMul : ℂ) = _
    rw [toCircle_add]
    change ((f (Additive.ofMul (toCircle x) + Additive.ofMul (toCircle y))).toMul : ℂ) = _
    rw [map_add]
    rfl
  obtain ⟨n, hn⟩ := nonzero_fourier F Fzero
  refine ⟨n, ?_⟩
  intro z
  obtain ⟨x, hx⟩ := (homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).surjective z.toMul
  rw [homeomorphCircle_apply] at hx
  have hz : Additive.ofMul (toCircle x) = z := congrArg Additive.ofMul hx
  rw [← hz]
  have h : fourier (-n) x * F x = 1 := by
    refine character_integral (fun y => fourier (-n) y * F y) ?_ hn x
    intro a b
    simp only [Fadd, fourier_apply, smul_add, toCircle_add, Circle.coe_mul]
    ring
  have hi : fourier n x * fourier (-n) x = 1 := by
    rw [← fourier_add, add_neg_cancel, fourier_zero]
  have hfx : F x = fourier n x := by
    calc
      F x = (fourier n x * fourier (-n) x) * F x := by rw [hi, one_mul]
      _ = fourier n x := by rw [mul_assoc, h, mul_one]
  rw [fourier_apply, toCircle_zsmul] at hfx
  change (f (Additive.ofMul (toCircle x))).toMul = toCircle x ^ n
  exact Circle.ext hfx

end Q473.Variety
