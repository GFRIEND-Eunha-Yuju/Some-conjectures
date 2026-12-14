import Mathlib

/-! Finite-dimensionality of the pieces occurring in the projection formulas. -/

namespace Q476.GeomFinitePowers

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

theorem finite_mul (A B : Submodule K E) [FiniteDimensional K A] [FiniteDimensional K B] :
    FiniteDimensional K (A * B : Submodule K E) := by
  first
  | infer_instance
  | have hA : A.FG := Module.Finite.iff_fg.mp inferInstance
    have hB : B.FG := Module.Finite.iff_fg.mp inferInstance
    exact Module.Finite.iff_fg.mpr (hA.mul hB)

theorem finite_pow (A : Submodule K E) [FiniteDimensional K A] (n : ℕ) :
    FiniteDimensional K (A ^ n : Submodule K E) := by
  first
  | infer_instance
  | have hA : A.FG := Module.Finite.iff_fg.mp inferInstance
    exact Module.Finite.iff_fg.mpr (hA.pow n)

theorem finite_map (A : Submodule K E) [FiniteDimensional K A] (φ : E →ₐ[K] E) :
    FiniteDimensional K (A.map φ.toLinearMap) := by
  infer_instance

theorem finite_of_finrank_pos (F : IntermediateField K E) (h : 0 < Module.finrank F E) :
    FiniteDimensional F E :=
  FiniteDimensional.of_finrank_pos h

end Q476.GeomFinitePowers
