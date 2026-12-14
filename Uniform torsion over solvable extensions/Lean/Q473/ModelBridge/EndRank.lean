import Mathlib

/-! Rank of a faithful order and integral coordinates for its automorphisms. -/

noncomputable section
namespace Q473.ModelBridge

section Faithful

variable {R H : Type*} [Ring R] [AddCommGroup H] [Module.Free ℤ H] [Module.Finite ℤ H]

/-- The image of the order is a sublattice of the endomorphisms of homology. -/
theorem end_finite_free (ρ : R →+* Module.End ℤ H) (hρ : Function.Injective ρ) :
    Module.Finite ℤ R ∧ Module.Free ℤ R := by
  let f : R →ₗ[ℤ] (H →ₗ[ℤ] H) := ρ.toAddMonoidHom.toIntLinearMap
  have hf : Function.Injective f := hρ
  refine ⟨Module.Finite.of_injective f hf, ?_⟩
  exact Module.Free.of_equiv (LinearEquiv.ofInjective f hf).symm

/-- A faithful action on homology of rank twice the dimension gives a
rank bound independent of the integral isomorphism class of the order. -/
theorem endRank_le (g : ℕ) (ρ : R →+* Module.End ℤ H) (hρ : Function.Injective ρ)
    (hdim : Module.finrank ℤ H = 2 * g) :
    Module.finrank ℤ R ≤ (2 * g) ^ 2 := by
  let f : R →ₗ[ℤ] (H →ₗ[ℤ] H) := ρ.toAddMonoidHom.toIntLinearMap
  calc
    Module.finrank ℤ R ≤ Module.finrank ℤ (H →ₗ[ℤ] H) :=
      LinearMap.finrank_le_finrank_of_injective (f := f) hρ
    _ = (2 * g) ^ 2 := by rw [Module.finrank_linearMap, hdim, pow_two]

end Faithful

variable (R : Type*) [Ring R] [Module.Free ℤ R] [Module.Finite ℤ R]

/-- The integral basis identifies composition with matrix multiplication. -/
def linearAutMatrixEquiv :
    (R ≃ₗ[ℤ] R) ≃* Matrix.GeneralLinearGroup (Fin (Module.finrank ℤ R)) ℤ :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv ℤ R).symm.trans
    (Matrix.GeneralLinearGroup.toLin' (Module.finBasis ℤ R)).symm

def linearAutToGL :
    (R ≃ₗ[ℤ] R) →* Matrix.GeneralLinearGroup (Fin (Module.finrank ℤ R)) ℤ :=
  (linearAutMatrixEquiv R).toMonoidHom

theorem linearAutToGL_injective : Function.Injective (linearAutToGL R) :=
  (linearAutMatrixEquiv R).injective

end Q473.ModelBridge
