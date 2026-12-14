import Mathlib

/-!
# Normalized number-field height on the multiplicative group

The first three laws are in the order used by Ratio.ratio_bound and
Threshold.repeated_side. Non-torsion yields the positive slope in §§3–4.
Computing enclosing rational intervals for heights is a separate step.
-/

namespace Q472.Height.NumberField

variable {K : Type*} [Field K] [_root_.NumberField K]

/-- Absolute logarithmic height, normalized by the field degree. -/
noncomputable def height (x : Kˣ) : ℝ :=
  _root_.Height.logHeight₁ (x : K) / (Module.finrank ℚ K : ℝ)

theorem height_mul_le (x y : Kˣ) : height (x * y) ≤ height x + height y := by
  simp only [height, Units.val_mul, ← add_div]
  exact div_le_div_of_nonneg_right (_root_.Height.logHeight₁_mul_le (x : K) (y : K))
    (Nat.cast_nonneg _)

theorem height_inv (x : Kˣ) : height x⁻¹ = height x := by
  simp only [height, Units.val_inv_eq_inv_val, _root_.Height.logHeight₁_inv]

theorem height_pow (x : Kˣ) (n : ℕ) : height (x ^ n) = (n : ℝ) * height x := by
  simp only [height, Units.val_pow_eq_pow_val, _root_.Height.logHeight₁_pow, mul_div_assoc]

/-- If the height were nonpositive, Northcott's finite set of height at most
zero would contain the infinite set of distinct powers. -/
theorem height_pos_of_not_isOfFinOrder (x : Kˣ) (hx : ¬ IsOfFinOrder x) :
    0 < height x := by
  have hdeg : 0 < Module.finrank ℚ K := Module.finrank_pos
  refine div_pos ?_ (Nat.cast_pos.mpr hdeg)
  by_contra! h
  have hi : Function.Injective (fun n : ℕ => ((x ^ n : Kˣ) : K)) := by
    intro i j hij
    exact (injective_pow_iff_not_isOfFinOrder.mpr hx) (Units.ext hij)
  refine (Set.infinite_range_of_injective hi) ?_
  refine (_root_.NumberField.finite_setOfPred_logHeight₁_le K 0).subset ?_
  rintro _ ⟨n, rfl⟩
  change _root_.Height.logHeight₁ ((x ^ n : Kˣ) : K) ≤ 0
  rw [Units.val_pow_eq_pow_val, _root_.Height.logHeight₁_pow]
  exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) h

/-- A rational slope works simultaneously for every power of this root. -/
theorem positive_rational_slope (x : Kˣ) (hx : ¬ IsOfFinOrder x) :
    ∃ δ : ℚ, 0 < δ ∧ (δ : ℝ) < height x ∧
      ∀ n : ℕ, (n : ℝ) * (δ : ℝ) ≤ height (x ^ n) := by
  obtain ⟨δ, hδ, hlt⟩ := exists_rat_btwn (height_pos_of_not_isOfFinOrder x hx)
  refine ⟨δ, by exact_mod_cast hδ, hlt, ?_⟩
  intro n
  rw [height_pow]
  exact mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg n)

end Q472.Height.NumberField
