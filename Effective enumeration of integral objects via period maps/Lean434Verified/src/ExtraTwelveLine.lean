import Mathlib

namespace Q478.Twelve
open scoped TensorProduct

theorem dyadic_pid : IsPrincipalIdealRing (Localization.Away (2 : ℤ)) := by
  constructor
  intro I
  rw [← IsLocalization.map_under (Submonoid.powers (2 : ℤ)) (Localization.Away (2 : ℤ)) I]
  exact Submodule.IsPrincipal.map_ringHom _ (by infer_instance)

theorem dyadic_line (M : Type*) [AddCommGroup M]
    [Module (Localization.Away (2 : ℤ)) M]
    [Module.Invertible (Localization.Away (2 : ℤ)) M] :
    Nonempty (Localization.Away (2 : ℤ) ≃ₗ[Localization.Away (2 : ℤ)] M) := by
  letI := dyadic_pid
  letI := Localization.Away.isDomain (by norm_num : (2 : ℤ) ≠ 0)
  obtain ⟨f⟩ := Module.Invertible.free_iff_linearEquiv.mp
    (inferInstance : Module.Free (Localization.Away (2 : ℤ)) M)
  exact ⟨f.symm⟩

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

theorem scalar_unit (e : R ≃ₗ[R] R) : IsUnit (e 1) := by
  refine isUnit_iff_exists_inv.mpr ⟨e.symm 1, ?_⟩
  rw [mul_comm, ← smul_eq_mul, ← e.map_smul, smul_eq_mul, mul_one, e.apply_symm_apply]

theorem value_unit (α : (M ⊗[R] M) ≃ₗ[R] R) (e : R ≃ₗ[R] M) :
    IsUnit (α (e 1 ⊗ₜ[R] e 1)) := by
  have h := scalar_unit (((TensorProduct.lid R R).symm.trans
    (TensorProduct.congr e e)).trans α)
  simpa only [LinearEquiv.trans_apply, TensorProduct.lid_symm_apply,
    TensorProduct.congr_tmul] using h

/-- The coefficients of all generators of a line with a fixed trivialization
of its tensor square are precisely one coset of the squares of units. -/
theorem generator_iff (α : (M ⊗[R] M) ≃ₗ[R] R) (e : R ≃ₗ[R] M) (a : R) :
    (∃ f : R ≃ₗ[R] M, a = α (f 1 ⊗ₜ[R] f 1)) ↔
      ∃ u : R, IsUnit u ∧ a = α (e 1 ⊗ₜ[R] e 1) * u^2 := by
  have eval (u : R) :
      α (e u ⊗ₜ[R] e u) = α (e 1 ⊗ₜ[R] e 1) * u^2 := by
    have hu : e u = u • e 1 := by rw [← e.map_smul, smul_eq_mul, mul_one]
    rw [hu, TensorProduct.smul_tmul_smul, α.map_smul, smul_eq_mul, sq, mul_comm]
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨e.symm (f 1), scalar_unit (f.trans e.symm), ?_⟩
    rw [← eval, e.apply_symm_apply]
  · rintro ⟨u, ⟨v, rfl⟩, rfl⟩
    let g : R ≃ₗ[R] R := LinearEquiv.smulOfUnit v
    have hg : g 1 = (v : R) := by
      change (v : R) * 1 = (v : R)
      exact mul_one _
    refine ⟨g.trans e, ?_⟩
    rw [LinearEquiv.trans_apply, hg, eval (v : R)]

end Q478.Twelve
