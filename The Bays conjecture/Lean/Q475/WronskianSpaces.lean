import Mathlib

namespace Q475

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

private theorem normalized_derivative_step (D : Derivation K F F) (z y : F) (hy : y ≠ 0) :
    D z / y = D (z / y) + (z / y) * (D y / y) := by
  have h := D.leibniz (z / y) y
  rw [div_mul_cancel₀ _ hy, smul_eq_mul, smul_eq_mul] at h
  rw [h, add_div, mul_div_assoc, mul_comm y, mul_div_cancel_right₀ _ hy, add_comm]

/-- The normalized entries of all Wronskian columns through order N lie in one
finitely generated space whenever the coefficients and logarithmic derivatives do. -/
theorem wronskianSpaces (D : Derivation K F F) (V W : Submodule K F)
    (hV : V.FG) (hW : W.FG) (N : ℕ) :
    ∃ U : Submodule K F, U.FG ∧ ∀ (a y : F), y ≠ 0 → a ∈ V → D y / y ∈ W →
      ∀ r ≤ N, D^[r] (a * y) / y ∈ U := by
  induction N with
  | zero =>
    refine ⟨V, hV, ?_⟩
    intro a y hy ha _ r hr
    rwa [Nat.eq_zero_of_le_zero hr, Function.iterate_zero_apply, mul_div_cancel_right₀ _ hy]
  | succ N ih =>
    obtain ⟨U, hU, h⟩ := ih
    refine ⟨U ⊔ (U.map D.toLinearMap ⊔ U * W),
      hU.sup ((hU.map D.toLinearMap).sup (hU.mul hW)), ?_⟩
    intro a y hy ha hw r hr
    cases r with
    | zero => exact Submodule.mem_sup_left (h a y hy ha hw 0 (Nat.zero_le N))
    | succ r =>
      have hz := h a y hy ha hw r (Nat.le_of_succ_le_succ hr)
      rw [Function.iterate_succ_apply', normalized_derivative_step D _ y hy]
      exact Submodule.mem_sup_right (Submodule.mem_sup.mpr
        ⟨_, ⟨_, hz, rfl⟩, _, Submodule.mul_mem_mul hz hw, rfl⟩)

end Q475
