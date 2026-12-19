import InertiaLocal

open Bridge434.Inertia
namespace Q478.External

variable {R A D F : Type} [CommRing R] [CommRing A] [CommRing D] [Field F]
    [Algebra R A] [Algebra R F] [Algebra D F]

/-- The base ring may already have inverted primes, so it need not map to D. -/
theorem extend_localized_base (p : Ideal D) [p.IsPrime] (φ : A →ₐ[R] F)
    (base : ∀ r : R, integralAt p (algebraMap R F r))
    {S : Set A} (hS : Algebra.adjoin R S = ⊤) :
    (∀ a ∈ S, integralAt p (φ a)) ↔
    ∃! ψ : A →+* (localAlgebra (F := F) ℤ p),
      ∀ a : A, (ψ a : F) = φ a := by
  let B : Subalgebra R F :=
    { (localAlgebra (F := F) ℤ p).toSubring with
      algebraMap_mem' := base }
  constructor
  · intro h
    have hc : ∀ a, φ a ∈ B := image_mem_of_generators φ B hS h
    let f := φ.toRingHom.codRestrict (localAlgebra (F := F) ℤ p).toSubring hc
    refine ⟨f, fun _ => rfl, ?_⟩
    intro g hg
    exact RingHom.ext fun a => Subtype.ext (hg a)
  · rintro ⟨ψ, hψ, _⟩ a _
    rw [← hψ a]
    exact (ψ a).property

#print axioms extend_localized_base
end Q478.External

