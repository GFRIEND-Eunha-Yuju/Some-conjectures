import Mathlib

/-!
The two last coordinates of the example in §6 have quotient u^(2m).
The logarithmic height on projective space in Mathlib uses all places
with their multiplicities. Dividing by [K : ℚ] gives the absolute height.
-/

namespace Q472.Sharpness.Projection

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
theorem powers_injective (u : K) (hu : u ≠ 0)
    (hinf : ∀ k : ℕ, 0 < k → u ^ k ≠ 1) :
    Function.Injective (fun n : ℕ => u ^ n) := by
  have aux (i j : ℕ) (hlt : i < j) (he : u ^ i = u ^ j) : False := by
    apply hinf (j - i) (by omega)
    apply mul_left_cancel₀ (pow_ne_zero i hu)
    rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one]
    exact he.symm
  intro i j he
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (aux i j hij he).elim
  · exact hij
  · exact (aux j i hij he.symm).elim

theorem positive_height (u : K) (hu : u ≠ 0)
    (hinf : ∀ k : ℕ, 0 < k → u ^ k ≠ 1) : 0 < Height.logHeight₁ u := by
  by_contra! h
  apply Set.infinite_range_of_injective (powers_injective u hu hinf)
  apply (NumberField.finite_setOfPred_logHeight₁_le K 0).subset
  rintro x ⟨n, rfl⟩
  change Height.logHeight₁ (u ^ n) ≤ 0
  rw [Height.logHeight₁_pow]
  exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) h

theorem projection_le (a b c : K) :
    Height.logHeight₁ (b / c) ≤ Height.logHeight ![a, b, c] := by
  have h : (![a, b, c] ∘ (![1, 2] : Fin 2 → Fin 3)) = ![b, c] := by
    funext i
    fin_cases i <;> rfl
  have hle := Height.logHeight_comp_le (![1, 2] : Fin 2 → Fin 3) ![a, b, c]
  rw [h] at hle
  rw [Height.logHeight₁_div_eq_logHeight]
  exact hle

/-- The three coordinates of the equation, before the right side is negated. -/
noncomputable def point (u : K) (n m : ℕ) (hn : 0 < n) :
    Projectivization K (Fin 3 → K) :=
  Projectivization.mk K ![(n : K) * 1 ^ n, (m : K) * u ^ m, (m : K) * (u⁻¹) ^ m] (by
    intro h
    have h0 : (n : K) * 1 ^ n = 0 := congrFun h (0 : Fin 3)
    rw [one_pow, mul_one] at h0
    exact (Nat.cast_ne_zero.mpr hn.ne') h0)

theorem degree_pos (K : Type*) [Field K] [NumberField K] :
    (0 : ℝ) < Module.finrank ℚ K := by
  have h := NumberField.totalWeight_pos K
  rw [NumberField.totalWeight_eq_finrank] at h
  exact_mod_cast h

theorem absolute_lower_bound (u : K) (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    (m : ℝ) * (2 * Height.logHeight₁ u / Module.finrank ℚ K) ≤
      Projectivization.logHeight (point u n m hn) / Module.finrank ℚ K := by
  have hm' : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h := projection_le ((n : K) * 1 ^ n) ((m : K) * u ^ m) ((m : K) * (u⁻¹) ^ m)
  rw [mul_div_mul_left _ _ hm', inv_pow, div_inv_eq_mul, ← pow_add, Height.logHeight₁_pow,
    Nat.cast_add] at h
  unfold point
  rw [Projectivization.logHeight_mk, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (degree_pos K).le
  rw [inv_pow]
  linarith

end Q472.Sharpness.Projection
