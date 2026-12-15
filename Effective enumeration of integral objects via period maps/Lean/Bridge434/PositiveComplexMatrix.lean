import Mathlib

namespace Positive
noncomputable section

variable (M : Type) [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]

def realMatrixEquiv : (M ≃ₗ[ℝ] M) ≃*
    (Matrix (Fin (Module.finrank ℝ M)) (Fin (Module.finrank ℝ M)) ℝ)ˣ :=
  ((Matrix.GeneralLinearGroup.toLin' (Module.finBasis ℝ M)).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ M)).symm

def complexMatrix : (M ≃ₗ[ℝ] M) →*
    (Matrix (Fin (Module.finrank ℝ M)) (Fin (Module.finrank ℝ M)) ℂ)ˣ :=
  (Matrix.GeneralLinearGroup.map (n := Fin (Module.finrank ℝ M)) (algebraMap ℝ ℂ)).comp
    (realMatrixEquiv M).toMonoidHom

theorem complexMatrix_injective : Function.Injective (complexMatrix M) := by
  intro A B h
  apply (realMatrixEquiv M).injective
  apply Units.ext
  apply Matrix.ext
  intro i j
  apply (algebraMap ℝ ℂ).injective
  exact congrArg (fun D : (Matrix (Fin (Module.finrank ℝ M)) (Fin (Module.finrank ℝ M)) ℂ)ˣ =>
    D.val i j) h

#print axioms complexMatrix_injective
end
end Positive
