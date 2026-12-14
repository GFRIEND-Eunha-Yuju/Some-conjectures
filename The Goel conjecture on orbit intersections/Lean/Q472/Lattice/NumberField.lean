import Q472.Lattice.Northcott
import Q472.Height.NumberField

/-! A common multiplier for the saturation of a finitely generated
subgroup of a number field's multiplicative group. The argument proves
existence and uses the normalized absolute logarithmic height. -/

namespace Q472.Lattice.NumberField

open Q472.Height.NumberField

theorem boundedDivision (K : Type*) [Field K] [_root_.NumberField K] :
    ∀ (r : ℕ) (g : (Fin r → ℤ) →+ Additive Kˣ),
      ∃ e : ℕ, 0 < e ∧ ∀ x : Additive Kˣ,
        (∃ n : ℕ, 0 < n ∧ ∃ z, n • x = g z) → ∃ y, e • x = g y := by
  have hzero : height (1 : Kˣ) = 0 := by
    simpa only [pow_zero, Nat.cast_zero, zero_mul] using height_pow (1 : Kˣ) 0
  refine Northcott.boundedDivision (fun x : Additive Kˣ => height x.toMul)
    hzero ?_ ?_ ?_ ?_
  · intro x
    have h := height_mul_le x.toMul x.toMul⁻¹
    rw [mul_inv_cancel, hzero, height_inv] at h
    change 0 ≤ height x.toMul
    linarith
  · intro x y
    exact height_mul_le x.toMul y.toMul
  · intro n x
    simpa using height_pow x.toMul n
  · intro C
    have hdeg : 0 < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
    have hinj : Function.Injective (fun x : Additive Kˣ => (x.toMul : K)) := by
      intro x y hxy
      exact Additive.toMul.injective (Units.ext hxy)
    refine ((_root_.NumberField.finite_setOfPred_logHeight₁_le K
      (C * (Module.finrank ℚ K : ℝ))).preimage hinj.injOn).subset ?_
    intro x hx
    change _root_.Height.logHeight₁ (x.toMul : K) ≤ C * (Module.finrank ℚ K : ℝ)
    exact (div_le_iff₀ hdeg).mp hx

end Q472.Lattice.NumberField
