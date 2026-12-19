import Mathlib
import OAI.NumberTheory.Transcendence.Geo.Scheme.Normalize

namespace Positive

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem nf_finite {A B : Type} [CommRing A] [CommRing B]
    {u : ℂ →+* A} {f : A →+* B} (hu : u.FiniteType) (hf : f.IsIntegral)
    {ι : Type} [Finite ι] {K : ι → Type} [∀ i, Field (K i)]
    (g : ∀ i, B →+* K i)
    (hinj : Function.Injective fun b => fun i => g i b)
    (he : ∀ i, ((g i).comp (f.comp u)).EssFiniteType) : f.Finite := by
  letI := u.toAlgebra
  letI := f.toAlgebra
  haveI : Algebra.FiniteType ℂ A := hu
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  letI : ∀ i, Algebra A (g i).range := fun i => ((g i).rangeRestrict.comp f).toAlgebra
  haveI : ∀ i, Module.Finite A (g i).range := by
    intro i
    change ((g i).rangeRestrict.comp f).Finite
    exact RingHom.IsIntegral.finite_of_into_field
      (RingHom.IsIntegral.trans _ _ hf
        (RingHom.isIntegral_of_surjective _ (g i).rangeRestrict_surjective))
      hu (g := (g i).range.subtype) Subtype.val_injective (he i)
  let embedding : B →ₗ[A] (∀ i, (g i).range) :=
    { toFun := fun b i => (g i).rangeRestrict b
      map_add' := fun x y => funext fun i => map_add (g i).rangeRestrict x y
      map_smul' := by
        intro a b
        funext i
        change (g i).rangeRestrict (f a * b) =
          (g i).rangeRestrict (f a) * (g i).rangeRestrict b
        exact map_mul _ _ _ }
  change Module.Finite A B
  exact Module.Finite.of_injective embedding fun _ _ h =>
    hinj (funext fun i => congrArg Subtype.val (congrFun h i))

end Positive
