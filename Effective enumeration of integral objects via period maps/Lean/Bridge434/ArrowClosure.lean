import Mathlib

namespace Q478.External

/-- The horizontal closure of an arrow over a field is the spectrum of
the image algebra. The ambient field is an extension of the fraction
field of the Dedekind base, so the base acts faithfully. -/
theorem arrow_closure_etale {R A F : Type} [CommRing R] [IsDedekindDomain R]
    [CommRing A] [Algebra R A] [Module.Finite R A] [Algebra.FormallyUnramified R A]
    [Field F] [Algebra R F] [FaithfulSMul R F] (f : A →ₐ[R] F) :
    Module.Finite R f.range ∧ Algebra.Etale R f.range ∧ IsDedekindDomain f.range := by
  have hf : Function.Surjective f.rangeRestrict := by
    rintro ⟨y, x, hx⟩
    exact ⟨x, Subtype.ext hx⟩
  letI : Module.Finite R f.range := Module.Finite.of_surjective f.rangeRestrict.toLinearMap hf
  letI : Algebra.FormallyUnramified R f.range :=
    Algebra.FormallyUnramified.of_surjective f.rangeRestrict hf
  have hi : Function.Injective (algebraMap R f.range) := by
    intro x y h
    exact FaithfulSMul.algebraMap_injective R F (congrArg (fun z : f.range => (z : F)) h)
  letI : FaithfulSMul R f.range := (faithfulSMul_iff_algebraMap_injective R f.range).mpr hi
  letI : Module.IsTorsionFree R f.range := by infer_instance
  letI : Module.Flat R f.range := by infer_instance
  letI : Algebra.FinitePresentation R f.range := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact ⟨inferInstance, Algebra.Etale.of_formallyUnramified_of_flat,
    IsDedekindDomain.of_formallyUnramified R f.range⟩

#print axioms arrow_closure_etale
end Q478.External

