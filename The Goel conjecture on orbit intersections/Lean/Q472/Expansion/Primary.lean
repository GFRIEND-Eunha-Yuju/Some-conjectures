import Mathlib

/-!
Section 3 of Q472. Distinct roots give independent primary subspaces.
The vanishing power for each starting vector also kills its entire chain.
-/

namespace Q472.Expansion.Primary

variable {ι V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A primary decomposition supplies independent subspaces for all chains,
even when their lengths differ. -/
theorem exists_independent (A : Module.End ℂ V) (a : ι → ℂ) (d : ι → ℕ)
    (x : ι → V) (ha : Function.Injective a)
    (hx : ∀ i, ((A - a i • 1) ^ (d i + 1)) (x i) = 0) :
    ∃ S : ι → Submodule ℂ V, iSupIndep S ∧
      ∀ i (j : Fin (d i + 1)), ((A - a i • 1) ^ j.val) (x i) ∈ S i := by
  refine ⟨A.maxGenEigenspace ∘ a, A.independent_maxGenEigenspace.comp ha, ?_⟩
  intro i j
  apply (A.mem_maxGenEigenspace (a i) _).2
  refine ⟨d i + 1, ?_⟩
  rw [← Module.End.mul_apply, ← pow_add, Nat.add_comm (d i + 1) j.val,
    pow_add, Module.End.mul_apply, hx i, map_zero]

end Q472.Expansion.Primary
