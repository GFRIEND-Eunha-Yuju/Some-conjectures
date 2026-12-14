import Mathlib
import Q476.GeomKernel

/-! The pivot contributes no condition in the quotient by the range of D. -/

namespace Q476.GeomKernelSharp

variable {K V W J : Type*} [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Fintype J]

/-- Apply the quotient map only to indices distinct from the pivot, then
fill the omitted entry with the nonzero vector itself. -/
theorem exists_simultaneous_lift_at (D : V →ₗ[K] W) (M : J → V →ₗ[K] W)
    (hD : Function.Injective D)
    (hdim : (Fintype.card J - 1) * (Module.finrank K W - Module.finrank K V) <
      Module.finrank K V) (j₀ : J) (hzero : D = M j₀) :
    ∃ v : V, v ≠ 0 ∧ ∃ w : J → V, w j₀ = v ∧ ∀ j, D (w j) = M j v := by
  classical
  have fewer : Fintype.card {j : J // j ≠ j₀} < Fintype.card J :=
    Fintype.card_subtype_lt (p := fun j : J => j ≠ j₀) (x := j₀) (by simp)
  have bound : Fintype.card {j : J // j ≠ j₀} ≤ Fintype.card J - 1 := by omega
  obtain ⟨v, hv, z, hz⟩ := GeomKernel.exists_simultaneous_lift D
    (fun j : {j : J // j ≠ j₀} => M j.val) hD
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ bound) hdim)
  let w : J → V := fun j => if h : j = j₀ then v else z ⟨j, h⟩
  refine ⟨v, hv, w, by simp [w], ?_⟩
  intro j
  by_cases h : j = j₀
  · subst j
    simp [w, hzero]
  · simpa only [w, dif_neg h] using hz ⟨j, h⟩

end Q476.GeomKernelSharp
