import ArrowLift

namespace Q478.External

theorem arrow_reduction {R S D F k : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FormallyUnramified R S] [Algebra.EssFiniteType R S]
    [Algebra.IsIntegral R S] [CommRing D] [IsDomain D] [IsIntegrallyClosed D]
    [Algebra R D] [Field F] [Algebra D F] [IsFractionRing D F]
    [Algebra R F] [IsScalarTower R D F] [CommRing k] [Nontrivial k]
    (φ ψ : S →ₐ[R] F) (r : D →+* k) (σ : D → D) (τ : F → F)
    (hr : ∀ x, r (σ x) = r x)
    (he : ∀ x : D, τ (algebraMap D F x) = algebraMap D F (σ x))
    (h : ∀ s, φ s = τ (ψ s)) : φ = ψ := by
  obtain ⟨f,hf,_⟩ := integral_arrow_lift (D := D) φ
  obtain ⟨g,hg,_⟩ := integral_arrow_lift (D := D) ψ
  have hfg : f = g := by
    apply arrow_rigidity f g r
    intro s
    have hs : f s = σ (g s) := by
      apply IsFractionRing.injective D F
      rw [hf, ← he, hg, h]
    rw [hs, hr]
  exact AlgHom.ext fun s => by rw [← hf, ← hg, hfg]

#print axioms arrow_reduction
end Q478.External
