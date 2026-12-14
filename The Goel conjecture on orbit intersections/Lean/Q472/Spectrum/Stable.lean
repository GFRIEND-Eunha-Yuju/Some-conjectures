import Mathlib

/-!
Q472, spectral reduction. After a shift by the ambient dimension, no
nonzero vector on the tail can be killed by a later iterate. This removes
the zero primary component before passing to arithmetic progressions.
The bound works over the original field, without a splitting hypothesis.
-/

namespace Q472.Spectrum.Stable

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The dimension is a uniform shift, including for singular endomorphisms. -/
theorem shift_finrank (A : Module.End K V) (x : V) (n : ℕ) :
    (A ^ n) ((A ^ (Module.finrank K V)) x) = 0 →
      (A ^ (Module.finrank K V)) x = 0 := by
  intro h
  have hx : x ∈ LinearMap.ker (A ^ (n + Module.finrank K V)) := by
    rw [LinearMap.mem_ker, pow_add, Module.End.mul_apply]
    exact h
  exact LinearMap.mem_ker.mp (A.ker_pow_le_ker_pow_finrank (n + Module.finrank K V) hx)

/-- The same shift works for every starting vector and every later power. -/
theorem exists_shift (A : Module.End K V) :
    ∃ k : ℕ, ∀ x : V, ∀ n : ℕ, (A ^ n) ((A ^ k) x) = 0 → (A ^ k) x = 0 :=
  ⟨Module.finrank K V, shift_finrank A⟩

end Q472.Spectrum.Stable
