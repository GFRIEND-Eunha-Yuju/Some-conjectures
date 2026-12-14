import Mathlib

/-!
# The local ring at a curve on a smooth surface

The conormal map of the residue homomorphism splits over the local ring.
Its image is the kernel of the map on differentials. Surjectivity of the
residue homomorphism makes the resulting isomorphism residue-field linear.
-/

namespace Q476.GeomDVR

open scoped TensorProduct
open IsLocalRing Module

variable (k A : Type*) [Field k] [CommRing A] [IsLocalRing A] [Algebra k A]
  [Algebra.FormallySmooth k A] [Algebra.FormallySmooth k (ResidueField A)]

theorem cotangent_equiv_ker :
    Nonempty (CotangentSpace A ≃ₗ[ResidueField A]
      LinearMap.ker (KaehlerDifferential.mapBaseChange k A (ResidueField A))) := by
  have hs : Function.Surjective (algebraMap A (ResidueField A)) :=
    residue_surjective (R := A)
  have hm : RingHom.ker (algebraMap A (ResidueField A)) = maximalIdeal A :=
    ker_residue (R := A)
  obtain ⟨l, hl⟩ := (Algebra.FormallySmooth.iff_split_injection (R := k) hs).mp
    (inferInstance : Algebra.FormallySmooth k (ResidueField A))
  have hi : Function.Injective
      (KaehlerDifferential.kerCotangentToTensor k A (ResidueField A)) := by
    have hleft : Function.LeftInverse l
        (KaehlerDifferential.kerCotangentToTensor k A (ResidueField A)) :=
      fun x => DFunLike.congr_fun hl x
    exact hleft.injective
  let d := KaehlerDifferential.mapBaseChange k A (ResidueField A)
  have he : Nonempty ((maximalIdeal A).Cotangent ≃ₗ[A]
      (LinearMap.ker d).restrictScalars A) := by
    dsimp only [d]
    rw [← hm, ← KaehlerDifferential.range_kerCotangentToTensor k A (ResidueField A) hs]
    exact ⟨LinearEquiv.ofInjective _ hi⟩
  obtain ⟨e⟩ := he
  let f : CotangentSpace A →ₗ[A] LinearMap.ker d := e.toLinearMap
  exact ⟨LinearEquiv.ofBijective (f.extendScalarsOfSurjective hs) e.bijective⟩

theorem cotangent_finrank
    (hfiber : finrank (ResidueField A) (ResidueField A ⊗[A] Ω[A⁄k]) = 2)
    (hres : finrank (ResidueField A) Ω[ResidueField A⁄k] = 1) :
    finrank (ResidueField A) (CotangentSpace A) = 1 := by
  have hf : FiniteDimensional (ResidueField A) (ResidueField A ⊗[A] Ω[A⁄k]) :=
    Module.finite_of_finrank_pos (by rw [hfiber]; decide)
  obtain ⟨e⟩ := cotangent_equiv_ker k A
  have hr := (KaehlerDifferential.mapBaseChange k A (ResidueField A)).finrank_range_add_finrank_ker
  have hs : Function.Surjective (algebraMap A (ResidueField A)) :=
    residue_surjective (R := A)
  rw [LinearMap.range_eq_top.mpr
    (KaehlerDifferential.mapBaseChange_surjective k A (ResidueField A) hs),
    finrank_top, hres, hfiber, ← e.finrank_eq] at hr
  omega

theorem dvr_of_finrank [IsDomain A] [IsNoetherianRing A]
    (hfiber : finrank (ResidueField A) (ResidueField A ⊗[A] Ω[A⁄k]) = 2)
    (hres : finrank (ResidueField A) Ω[ResidueField A⁄k] = 1) :
    IsDiscreteValuationRing A :=
  IsLocalRing.finrank_CotangentSpace_eq_one_iff.mp (cotangent_finrank k A hfiber hres)

end Q476.GeomDVR
