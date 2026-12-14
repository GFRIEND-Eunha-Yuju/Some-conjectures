import Q473.HeightBridge.Peaks

/-! Local normalization of projective coordinates and homogeneous ratios. -/

namespace Q473.Height

variable {k D : Type*} [Field k]

/-- Divide by a coordinate of largest absolute value. The selected
coordinate becomes exactly one, including at nonarchimedean places. -/
theorem normalize_at_place [Fintype D] [Nonempty D]
    (v : AbsoluteValue k ℝ) (x : D → k) (hx : x ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ (∀ j, v ((c • x) j) ≤ 1) ∧ ∃ i, (c • x) i = 1 := by
  obtain ⟨i, hi⟩ := peak_attained v x
  have hxi : x i ≠ 0 := v.pos_iff.mp ((peak_pos v hx).trans_le hi.le)
  refine ⟨(x i)⁻¹, inv_ne_zero hxi, ?_, i, inv_mul_cancel₀ hxi⟩
  intro j
  refine (le_peak v ((x i)⁻¹ • x) j).trans ?_
  rw [peak_smul, hi, ← map_mul, inv_mul_cancel₀ hxi, map_one]

/-- A denominator nonzero after rescaling was nonzero originally.
The numerator and the denominator power acquire the same scalar factor. -/
theorem rescaled_fraction (x : D → k) {P Q : MvPolynomial D k} {d r : ℕ}
    (hP : P.IsHomogeneous (d * r)) (hQ : Q.IsHomogeneous d) {c : k} (hc : c ≠ 0)
    (h : MvPolynomial.eval (c • x) Q ≠ 0) :
    MvPolynomial.eval x Q ≠ 0 ∧
      MvPolynomial.eval x P / MvPolynomial.eval x Q ^ r =
        MvPolynomial.eval (c • x) P / MvPolynomial.eval (c • x) Q ^ r := by
  constructor
  · intro hz
    apply h
    rw [hQ.eval_smul c x, hz, mul_zero]
  · rw [hP.eval_smul c x, hQ.eval_smul c x, pow_mul, mul_pow,
      mul_div_mul_left _ _ (pow_ne_zero r (pow_ne_zero d hc))]

end Q473.Height
