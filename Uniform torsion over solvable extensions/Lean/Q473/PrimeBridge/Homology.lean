import Mathlib

/-! Coordinate choices and finite freeness for a faithful integral homology action. -/

namespace Q473.PrimeBridge

/-- Choose integral coordinates of the prescribed homology rank. -/
noncomputable def homologyCoordinates {H : Type} [AddCommGroup H]
    [Module.Free ℤ H] [Module.Finite ℤ H] {g : ℕ} (hH : Module.finrank ℤ H = 2 * g) :
    H ≃ₗ[ℤ] (Fin (2 * g) → ℤ) :=
  (Module.finBasisOfFinrankEq ℤ H hH).equivFun

/-- A faithful action on a finite free integral lattice makes the acting ring
finite free as an additive group, without any commutativity assumption on it. -/
theorem endomorphismOrder_free_finite {H R : Type} [AddCommGroup H]
    [Module.Free ℤ H] [Module.Finite ℤ H] [Ring R]
    (ρ : R →+* Module.End ℤ H) (hρ : Function.Injective ρ) :
    Module.Free ℤ R ∧ Module.Finite ℤ R := by
  let f : R →ₗ[ℤ] (H →ₗ[ℤ] H) := ρ.toAddMonoidHom.toIntLinearMap
  have hf : Function.Injective f := hρ
  letI : Module.Finite ℤ R := Module.Finite.of_injective f hf
  letI : Module.IsTorsionFree ℤ R := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro n r hnr
    by_cases hn : n = 0
    · exact Or.inl hn
    right
    apply hf
    rw [map_zero]
    have hz : n • f r = 0 := by rw [← map_smul, hnr, map_zero]
    apply LinearMap.ext
    intro x
    have hx : n • (f r x) = 0 := DFunLike.congr_fun hz x
    exact (smul_eq_zero.mp hx).resolve_left hn
  exact ⟨Module.free_of_finite_type_torsion_free', inferInstance⟩

end Q473.PrimeBridge
