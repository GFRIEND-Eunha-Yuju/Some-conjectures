import Mathlib

/-!
The traces used to bound roots are rational integers. The embedding
formula expresses the same traces as finite sums of complex numbers.
-/

namespace Q472.Lattice.TraceIntegral

variable {K : Type*} [Field K] [_root_.NumberField K]

theorem trace_integer (y : K) (n : ℕ) (hn : 0 < n) (hy : IsIntegral ℤ (y ^ n))
    (a : K) (ha : IsIntegral ℤ a) :
    ∃ z : ℤ, (z : ℚ) = Algebra.trace ℚ K (a * y) := by
  have hi : IsIntegral ℤ (a * y) := ha.mul (IsIntegral.of_pow hn hy)
  have ht : IsIntegral ℤ (Algebra.trace ℚ K (a * y)) := Algebra.isIntegral_trace hi
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp ht
  exact ⟨z, by simpa using hz⟩

theorem trace_complex (x : K) :
    (Algebra.trace ℚ K x : ℂ) = ∑ σ : K →ₐ[ℚ] ℂ, σ x := by
  simpa using (trace_eq_sum_embeddings (K := ℚ) (L := K) ℂ (x := x))

end Q472.Lattice.TraceIntegral
