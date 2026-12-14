import Mathlib

/-! Integer matrix factorizations in the coordinates of a common basis. -/

namespace Q476.Growth

/-- An integral right factor records a choice of coefficients for each column. -/
theorem matrix_factor_iff {V I J : Type*} [AddCommGroup V] [Module ℤ V]
    {r : ℕ} [Fintype I] (b : Module.Basis (Fin r) ℤ V) (v : I → V) (w : J → V) :
    (∃ A : Matrix I J ℤ, b.toMatrix v * A = b.toMatrix w) ↔
      ∀ j : J, ∃ c : I → ℤ, ∑ i, c i • v i = w j := by
  have entry (A : Matrix I J ℤ) (k : Fin r) (j : J) :
      (b.toMatrix v * A) k j = b.coord k (∑ i, A i j • v i) := by
    rw [Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [map_zsmul, zsmul_eq_mul, Int.cast_id, mul_comm, b.toMatrix_apply, b.coord_apply]
  constructor
  · rintro ⟨A, hA⟩ j
    refine ⟨fun i => A i j, b.repr.injective ?_⟩
    apply Finsupp.ext
    intro k
    change b.coord k (∑ i, A i j • v i) = b.toMatrix w k j
    rw [← entry, hA]
  · intro columns
    choose c hc using columns
    refine ⟨Matrix.of (fun i j => c j i), ?_⟩
    apply Matrix.ext
    intro k j
    rw [entry]
    exact congrArg (b.coord k) (hc j)

end Q476.Growth
