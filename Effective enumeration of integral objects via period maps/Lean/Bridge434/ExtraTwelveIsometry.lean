import ExtraTwelveLine

namespace Q478.Twelve
open scoped TensorProduct

variable {R : Type*} [CommRing R] {M N : Type*}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem line_isometry_iff (α : (M ⊗[R] M) ≃ₗ[R] R) (β : (N ⊗[R] N) ≃ₗ[R] R)
    (e : R ≃ₗ[R] M) (f : R ≃ₗ[R] N) :
    (∃ g : M ≃ₗ[R] N, ∀ x y : M, α (x ⊗ₜ[R] y) = β (g x ⊗ₜ[R] g y)) ↔
    ∃ u : R, IsUnit u ∧ α (e 1 ⊗ₜ[R] e 1) = β (f 1 ⊗ₜ[R] f 1) * u^2 := by
  rw [← generator_iff β f]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨e.trans g, hg _ _⟩
  · rintro ⟨k, hk⟩
    refine ⟨e.symm.trans k, ?_⟩
    intro x y
    obtain ⟨r, rfl⟩ := e.surjective x
    obtain ⟨s, rfl⟩ := e.surjective y
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    have he (a : R) : e a = a • e 1 := by rw [← e.map_smul, smul_eq_mul, mul_one]
    have hκ (a : R) : k a = a • k 1 := by rw [← k.map_smul, smul_eq_mul, mul_one]
    rw [he r, he s, hκ r, hκ s, TensorProduct.smul_tmul_smul,
      TensorProduct.smul_tmul_smul, α.map_smul, β.map_smul, hk]

theorem line_realizes_unit (u : R) (hu : IsUnit u) :
    ∃ α : (R ⊗[R] R) ≃ₗ[R] R, α (1 ⊗ₜ[R] 1) = u := by
  obtain ⟨v, rfl⟩ := hu
  let g : R ≃ₗ[R] R := LinearEquiv.smulOfUnit v
  refine ⟨(TensorProduct.lid R R).trans g, ?_⟩
  rw [LinearEquiv.trans_apply, TensorProduct.lid_tmul, one_smul]
  change (v : R) * 1 = (v : R)
  exact mul_one _

end Q478.Twelve
