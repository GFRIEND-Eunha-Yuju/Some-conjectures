import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! Bounds for the integer trace coordinates of a prospective root. -/
namespace Q474.Decision.FieldCode

variable {K : Type*} [Field K]

/-- Clearing the denominator of the target also clears the denominator of any root. -/
theorem integral_scaled_root {x y : K} {D d : ℕ} (hd : 0 < d) (hxy : x ^ d = y)
    (hy : IsIntegral ℤ ((D : K) * y)) : IsIntegral ℤ ((D : K) * x) := by
  have hint : IsIntegral ℤ (D : K) := by
    simpa using (isIntegral_algebraMap (R := ℤ) (A := K) (x := (D : ℤ)))
  apply IsIntegral.of_pow hd
  rw [mul_pow, hxy]
  cases d with
  | zero => exact (Nat.lt_irrefl 0 hd).elim
  | succ d =>
    rw [pow_succ, mul_assoc]
    exact (hint.pow d).mul hy

/-- The bound is valid for every exponent at least one. -/
theorem root_embedding_bound {x y : K} {Y d : ℕ}
    (hd : 0 < d) (hxy : x ^ d = y) (hY : 1 ≤ Y)
    (hyB : ∀ σ : K →+* ℂ, ‖σ y‖ ≤ (Y : ℝ)) (σ : K →+* ℂ) :
    ‖σ x‖ ≤ (Y : ℝ) := by
  by_cases hx : ‖σ x‖ ≤ 1
  · exact hx.trans (by exact_mod_cast hY)
  have h := pow_le_pow_right₀ (le_of_not_ge hx) hd
  rw [pow_one, ← norm_pow, ← map_pow, hxy] at h
  exact h.trans (hyB σ)

variable [NumberField K]

/-- A bound at every complex embedding gives an integer interval for the trace. -/
theorem bounded_integer_trace (z : K) (M : ℕ) (hz : IsIntegral ℤ z)
    (hb : ∀ σ : K →+* ℂ, ‖σ z‖ ≤ (M : ℝ)) :
    ∃ t : ℤ, (t : ℚ) = Algebra.trace ℚ K z ∧
      t.natAbs ≤ Module.finrank ℚ K * M := by
  classical
  have htr : IsIntegral ℤ (Algebra.trace ℚ K z) := Algebra.isIntegral_trace hz
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp htr
  have ht' : (t : ℚ) = Algebra.trace ℚ K z := by simpa using ht
  refine ⟨t, ht', ?_⟩
  have he : (t : ℂ) = ∑ σ : K →ₐ[ℚ] ℂ, σ z := by
    rw [← trace_eq_sum_embeddings ℂ, ← ht']
    simp
  have hle : (t.natAbs : ℝ) ≤ ((Module.finrank ℚ K * M : ℕ) : ℝ) := by
    calc
      _ = ‖(t : ℂ)‖ := by rw [Nat.cast_natAbs, Int.cast_abs, Complex.norm_intCast]
      _ = ‖∑ σ : K →ₐ[ℚ] ℂ, σ z‖ := congrArg norm he
      _ ≤ ∑ σ : K →ₐ[ℚ] ℂ, ‖σ z‖ := norm_sum_le _ _
      _ ≤ ∑ _σ : K →ₐ[ℚ] ℂ, (M : ℝ) := Finset.sum_le_sum fun σ _ => hb σ.toRingHom
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, AlgHom.card ℚ K ℂ,
          nsmul_eq_mul, Nat.cast_mul]
  exact_mod_cast hle

/-- All coefficients relative to the trace dual of the power basis lie in one box. -/
theorem bounded_root_trace {a x y : K} {d : ℕ} (hd : 0 < d) (hxy : x ^ d = y)
    (A Y D : ℕ) (hA : 1 ≤ A) (hY : 1 ≤ Y)
    (ha : IsIntegral ℤ a) (hy : IsIntegral ℤ ((D : K) * y))
    (haB : ∀ σ : K →+* ℂ, ‖σ a‖ ≤ (A : ℝ))
    (hyB : ∀ σ : K →+* ℂ, ‖σ y‖ ≤ (Y : ℝ)) (n i : ℕ) (hi : i ≤ n) :
    ∃ t : ℤ, (t : ℚ) = Algebra.trace ℚ K ((D : K) * x * a ^ i) ∧
      t.natAbs ≤ Module.finrank ℚ K * D * Y * A ^ n := by
  rw [Nat.mul_assoc (Module.finrank ℚ K) D Y,
    Nat.mul_assoc (Module.finrank ℚ K) (D * Y) (A ^ n)]
  apply bounded_integer_trace _ _ ((integral_scaled_root hd hxy hy).mul (ha.pow i))
  intro σ
  rw [map_mul, map_mul, map_natCast, map_pow, norm_mul, norm_mul, norm_pow,
    Complex.norm_natCast, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
  have hpow : ‖σ a‖ ^ i ≤ (A : ℝ) ^ n :=
    (pow_le_pow_left₀ (norm_nonneg _) (haB σ) i).trans
      (pow_le_pow_right₀ (by exact_mod_cast hA) hi)
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (root_embedding_bound hd hxy hY hyB σ) (Nat.cast_nonneg _))
    hpow (pow_nonneg (norm_nonneg _) _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

end Q474.Decision.FieldCode
