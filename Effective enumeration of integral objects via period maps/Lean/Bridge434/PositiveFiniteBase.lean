import Mathlib
import OAI.NumberTheory.Transcendence.Geo.Point.Basic

open AlgebraicGeometry
namespace Positive

theorem finite_base {F M : IntermediateField ℚ ℂ} [NumberField F] [NumberField M]
    (h : F ≤ M) : IsFinite (Sp.map (IntermediateField.inclusion h).toRingHom) := by
  letI : Algebra F M := (IntermediateField.inclusion h).toRingHom.toAlgebra
  unfold Sp.map
  rw [IsFinite.SpecMap_iff]
  change Module.Finite F M
  exact Module.Finite.of_restrictScalars_finite ℚ F M

#print axioms finite_base
end Positive
