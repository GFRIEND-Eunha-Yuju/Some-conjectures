import Mathlib

namespace Q478.Forms

variable {R A K : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
  [CommRing A] [Algebra R A] [Field K] [Algebra R K] [IsFractionRing R K]

/-- The affine extension step on each normal integral component of an overlap.
The generic section is expressed by its map from the original finite algebra. -/
theorem extendGenericSection [Module.Finite R A] (s : A →ₐ[R] K) :
    ∃! t : A →ₐ[R] R, ∀ a, algebraMap R K (t a) = s a := by
  have hinj := IsFractionRing.injective R K
  have lift : ∀ a : A, ∃ r : R, algebraMap R K r = s a := by
    intro a
    exact IsIntegrallyClosed.algebraMap_eq_of_integral
      ((Algebra.IsIntegral.isIntegral (R := R) a).map s)
  choose f hf using lift
  let t : A →ₐ[R] R :=
    { toFun := f
      map_zero' := hinj (by rw [hf, map_zero, map_zero])
      map_one' := hinj (by rw [hf, map_one, map_one])
      map_add' := fun a b => hinj (by rw [hf, map_add, map_add, hf, hf])
      map_mul' := fun a b => hinj (by rw [hf, map_mul, map_mul, hf, hf])
      commutes' := fun r => hinj (by
        change algebraMap R K (f (algebraMap R A r)) = algebraMap R K r
        rw [hf, s.commutes]) }
  refine ⟨t, hf, ?_⟩
  intro u hu
  apply AlgHom.ext
  intro a
  exact hinj ((hu a).trans (hf a).symm)

end Q478.Forms
