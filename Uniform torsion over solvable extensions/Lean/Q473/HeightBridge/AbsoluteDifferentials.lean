import Mathlib

/-! A separable number field adds no absolute differentials. -/

namespace Q473.Height

variable (k F : Type) [Field k] [NumberField k] [Field F] [CharZero F] [Algebra k F]

theorem absoluteProjection_bijective :
    Function.Bijective (KaehlerDifferential.map ℚ k F F) := by
  have := Algebra.FormallyUnramified.of_isSeparable ℚ k
  refine ⟨?_, KaehlerDifferential.map_surjective ℚ k F⟩
  rw [← LinearMap.ker_eq_bot, ← KaehlerDifferential.range_mapBaseChange]
  apply eq_bot_iff.mpr
  rintro _ ⟨x, rfl⟩
  rw [Subsingleton.elim x 0, map_zero]
  exact Submodule.zero_mem _

noncomputable def absoluteDifferentials : Ω[F⁄k] ≃ₗ[F] Ω[F⁄ℚ] :=
  (LinearEquiv.ofBijective (KaehlerDifferential.map ℚ k F F)
    (absoluteProjection_bijective k F)).symm

@[simp] theorem absoluteDifferentials_symm_apply (x : Ω[F⁄ℚ]) :
    (absoluteDifferentials k F).symm x = KaehlerDifferential.map ℚ k F F x := rfl

@[simp] theorem absoluteDifferentials_D (x : F) :
    absoluteDifferentials k F (KaehlerDifferential.D k F x) =
      KaehlerDifferential.D ℚ F x := by
  apply (absoluteDifferentials k F).symm.injective
  rw [LinearEquiv.symm_apply_apply, absoluteDifferentials_symm_apply,
    KaehlerDifferential.map_D]
  rfl

end Q473.Height
