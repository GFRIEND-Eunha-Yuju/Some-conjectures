import ArrowRigidity

namespace Q478.External

variable {R S D F k : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FormallyUnramified R S] [Algebra.EssFiniteType R S]
    [Algebra.IsIntegral R S] [CommRing D] [IsDomain D] [IsIntegrallyClosed D]
    [Algebra R D] [Field F] [Algebra D F] [IsFractionRing D F]
    [Algebra R F] [IsScalarTower R D F] [CommRing k] [Nontrivial k]

theorem integral_arrow_lift (φ : S →ₐ[R] F) :
    ∃! ψ : S →ₐ[R] D, ∀ s, algebraMap D F (ψ s) = φ s := by
  have inj := IsFractionRing.injective D F
  have lift (s : S) : ∃ d : D, algebraMap D F d = φ s := by
    have hi : IsIntegral D (φ s) :=
      ((Algebra.IsIntegral.isIntegral (R := R) s).map φ).tower_top
    exact IsIntegrallyClosed.algebraMap_eq_of_integral hi
  choose f hf using lift
  let ψ : S →ₐ[R] D :=
    { toFun := f
      map_zero' := inj (by rw [hf, map_zero, map_zero])
      map_one' := inj (by rw [hf, map_one, map_one])
      map_add' := fun x y => inj (by rw [hf, map_add, map_add, hf, hf])
      map_mul' := fun x y => inj (by rw [hf, map_mul, map_mul, hf, hf])
      commutes' := fun r => inj (by
        change algebraMap D F (f (algebraMap R S r)) = _
        rw [hf, φ.commutes, ← IsScalarTower.algebraMap_apply]) }
  refine ⟨ψ, hf, fun g hg => ?_⟩
  exact AlgHom.ext fun s => inj ((hg s).trans (hf s).symm)

theorem integral_arrow_fixed (φ : S →ₐ[R] F) (r : D →+* k)
    (σ : D ≃ₐ[R] D) (τ : F ≃ₐ[R] F) (hr : ∀ x, r (σ x) = r x)
    (he : ∀ x : D, τ (algebraMap D F x) = algebraMap D F (σ x)) :
    ∀ s, τ (φ s) = φ s := by
  obtain ⟨ψ,hψ,_⟩ := integral_arrow_lift (D := D) φ
  intro s
  rw [← hψ s, he, arrow_fixed ψ r σ hr s]

#print axioms integral_arrow_fixed
end Q478.External
