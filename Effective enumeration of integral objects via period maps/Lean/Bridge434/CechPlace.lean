import CechWitness
import InertiaPlace

open AlgebraicGeometry CategoryTheory NumberField
namespace Bridge434.Cech
universe u
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 1800
variable {K A : Type u} [Field K] [NumberField K] [CommRing A] [Algebra (𝓞 K) A]
  {B : Scheme.{u}} (j : B ⟶ Spec (CommRingCat.of (𝓞 K))) (S : Finset A)

def basePrime (v : B) : PrimeSpectrum (𝓞 K) := j v

abbrev Place (j : B ⟶ Spec (CommRingCat.of (𝓞 K))) :=
  {v : B // (basePrime j v).asIdeal ≠ ⊥}

def witness_of_prime (v : B)
    {L : Type u} [Field L] [NumberField L] [Algebra K L]
    (φ : A →ₐ[𝓞 K] L) (p : Ideal (𝓞 L)) [hp : p.IsPrime]
    (h : p.LiesOver (basePrime j v).asIdeal)
    (he : p.ramificationIdx (𝓞 K) = 1)
    (hi : ∀ z ∈ S, Inertia.integralAt p (φ z)) : Witness j S v where
  L := L
  point := φ
  prime := ⟨p, hp⟩
  above := by
    change PrimeSpectrum.comap (algebraMap (𝓞 K) (𝓞 L)) ⟨p, hp⟩ = basePrime j v
    apply PrimeSpectrum.ext
    exact (p.over_def (basePrime j v).asIdeal).symm
  unramified := he
  integral := hi

end
end Bridge434.Cech

