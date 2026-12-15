import Mathlib

namespace Q478.Desc

variable {K A Ω : Type*} [Field K] [CommRing A] [Algebra K A]
  [FiniteDimensional K A] [Field Ω] [Algebra K Ω]

/-- A geometric point selects a residue field of degree bounded by the
dimension of the algebra. No reducedness or separability is required. -/
theorem split_residue (x : A →ₐ[K] Ω) :
    Function.Surjective (Ideal.Quotient.mkₐ K (RingHom.ker x)) ∧
    Function.Injective (Ideal.kerLiftAlg x) ∧
    (Ideal.kerLiftAlg x).comp (Ideal.Quotient.mkₐ K (RingHom.ker x)) = x ∧
    IsField (A ⧸ RingHom.ker x) ∧
    FiniteDimensional K (A ⧸ RingHom.ker x) ∧
    Module.finrank K (A ⧸ RingHom.ker x) ≤ Module.finrank K A := by
  have hs := Ideal.Quotient.mkₐ_surjective K (RingHom.ker x)
  haveI : (RingHom.ker x).IsPrime := RingHom.ker_isPrime x
  haveI : FiniteDimensional K (A ⧸ RingHom.ker x) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ K (RingHom.ker x)).toLinearMap hs
  haveI : IsArtinianRing (A ⧸ RingHom.ker x) := IsArtinianRing.of_finite K _
  refine ⟨hs, Ideal.kerLiftAlg_injective x, ?_, IsArtinianRing.isField_of_isDomain _,
    inferInstance, LinearMap.finrank_le_finrank_of_surjective
      (f := (Ideal.Quotient.mkₐ K (RingHom.ker x)).toLinearMap) hs⟩
  exact AlgHom.ext fun a => Ideal.kerLiftAlg_mk x a

end Q478.Desc
