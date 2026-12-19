import InertiaPlace
import InertiaLocal

open NumberField

namespace Bridge434.Inertia

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 2400000

variable {K E : Type} [Field K] [Field E] [NumberField K] [NumberField E]
    [Algebra K E] [IsGalois K E] (L : IntermediateField K E)
    {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra R (𝓞 L)] [Algebra R L] [IsScalarTower R (𝓞 L) L]

theorem exists_local_extension_iff (v : Ideal (𝓞 K)) (hv : v ≠ ⊥)
    (φ : A →ₐ[R] L) {S : Set A} (hS : Algebra.adjoin R S = ⊤) :
    (∃ (p : Ideal (𝓞 L)) (_ : p.IsPrime), p.LiesOver v ∧
      p.ramificationIdx (𝓞 K) = 1 ∧
      ∃! ψ : A →ₐ[R] (localAlgebra (F := L) R p),
        (localAlgebra (F := L) R p).val.comp ψ = φ) ↔
    (∃ w : Ideal (𝓞 E), w.IsPrime ∧ w.LiesOver v ∧
      w.inertia Gal(E/K) ≤ L.fixingSubgroup ∧
      ∀ s ∈ S, integralAt (w.under (𝓞 L)) (φ s)) := by
  rw [← exists_place_iff L v hv (fun p => ∀ s ∈ S, integralAt p (φ s))]
  constructor
  · rintro ⟨p, hp, hvp, he, h⟩
    exact ⟨p, hp, hvp, he, (local_extend_iff φ p hS).mpr h⟩
  · rintro ⟨p, hp, hvp, he, h⟩
    exact ⟨p, hp, hvp, he, (local_extend_iff φ p hS).mp h⟩

#print axioms exists_local_extension_iff
end Bridge434.Inertia
