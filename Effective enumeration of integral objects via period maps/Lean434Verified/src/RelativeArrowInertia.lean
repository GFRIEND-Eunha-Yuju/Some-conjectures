import ArrowRigidity
import InertiaLocal

open Bridge434.Inertia

namespace Q478.External

variable {R A D F k : Type} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing D] [IsDomain D] [Algebra R D] [Field F] [Algebra R F]
    [Algebra D F] [IsScalarTower R D F] [CommRing k] [Nontrivial k]

/-- The finite arrow algebra is over R. Only the target D is required
to be integrally closed in the field of the geometric arrow. -/
theorem relative_integral_arrow_lift [Module.Finite R A] [IsIntegrallyClosedIn D F]
    (φ : A →ₐ[R] F) :
    ∃! ψ : A →ₐ[R] D, ∀ a, algebraMap D F (ψ a) = φ a := by
  have hinj := IsIntegralClosure.algebraMap_injective D D F
  have lift : ∀ a : A, ∃ x : D, algebraMap D F x = φ a := by
    intro a
    apply IsIntegrallyClosedIn.isIntegral_iff.mp
    exact ((Algebra.IsIntegral.isIntegral (R := R) a).map φ).tower_top
  choose f hf using lift
  let ψ : A →ₐ[R] D :=
    { toFun := f
      map_zero' := hinj (by rw [hf, map_zero, map_zero])
      map_one' := hinj (by rw [hf, map_one, map_one])
      map_add' := fun a b => hinj (by rw [hf, map_add, map_add, hf, hf])
      map_mul' := fun a b => hinj (by rw [hf, map_mul, map_mul, hf, hf])
      commutes' := fun r => hinj (by
        rw [hf, φ.commutes, IsScalarTower.algebraMap_apply R D F]) }
  refine ⟨ψ, hf, ?_⟩
  intro u hu
  exact AlgHom.ext fun a => hinj ((hu a).trans (hf a).symm)

variable [Algebra.FormallyUnramified R A] [Algebra.EssFiniteType R A]

theorem finite_arrow_inertia [Module.Finite R A] [IsIntegrallyClosedIn D F]
    (φ : A →ₐ[R] F) (r : D →+* k) (σ : D ≃ₐ[R] D) (τ : F ≃ₐ[R] F)
    (hσ : ∀ x, r (σ x) = r x)
    (hτ : ∀ x, τ (algebraMap D F x) = algebraMap D F (σ x)) :
    ∀ a, τ (φ a) = φ a := by
  obtain ⟨ψ, hψ, _⟩ := relative_integral_arrow_lift (D := D) φ
  intro a
  rw [← hψ a, hτ, arrow_fixed ψ r σ hσ a]

theorem local_arrow_inertia (p : Ideal D) [p.IsPrime]
    (φ : A →ₐ[R] F) {S : Set A} (hS : Algebra.adjoin R S = ⊤)
    (h : ∀ s ∈ S, integralAt p (φ s))
    (r : localAlgebra (F := F) R p →+* k)
    (σ : localAlgebra (F := F) R p ≃ₐ[R] localAlgebra (F := F) R p)
    (τ : F ≃ₐ[R] F) (hσ : ∀ x, r (σ x) = r x)
    (hτ : ∀ x : localAlgebra (F := F) R p, τ (x : F) = (σ x : F)) :
    ∀ a, τ (φ a) = φ a := by
  obtain ⟨ψ, hψ, _⟩ := (local_extend_iff φ p hS).mp h
  intro a
  have he : (ψ a : F) = φ a := DFunLike.congr_fun hψ a
  rw [← he, hτ, arrow_fixed ψ r σ hσ a]

#print axioms finite_arrow_inertia
#print axioms local_arrow_inertia
end Q478.External


