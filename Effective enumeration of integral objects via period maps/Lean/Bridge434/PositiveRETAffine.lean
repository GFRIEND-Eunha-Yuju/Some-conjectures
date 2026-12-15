import PositiveResolveRETLLP

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace Positive

set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

theorem ret_affine {X : Scheme.{0}} [IsIntegral X] [IsAffine X]
    [IsIntegrallyClosed Γ(X, ⊤)] (U : X.Opens) [Nonempty U] : IntegralLLP U.ι := by
  let f := Sp.map (algebraMap Γ(X, ⊤) (FractionRing Γ(X, ⊤)))
  haveI : IsDominant f := by
    constructor
    change DenseRange (PrimeSpectrum.comap (algebraMap Γ(X, ⊤) (FractionRing Γ(X, ⊤))))
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective _ _)]
    exact bot_le
  let g := f ≫ X.isoSpec.inv
  haveI : IsDominant g := by unfold g; infer_instance
  have hr : Set.range g ⊆ Set.range U.ι := by
    rw [U.range_ι]
    obtain ⟨x⟩ := ‹Nonempty U›
    obtain ⟨_, hy, z, rfl⟩ := dense_iff_inter_open.mp g.denseRange _ U.isOpen
      ⟨x.val, x.property⟩
    rintro _ ⟨w, rfl⟩
    rwa [Subsingleton.elim w z]
  let j := IsOpenImmersion.lift U.ι g hr
  have hj : j ≫ U.ι = g := IsOpenImmersion.lift_fac _ _ _
  haveI : IsDominant j := by
    constructor
    have he : Set.range j = U.ι ⁻¹' Set.range g := by
      rw [← hj]
      ext x
      constructor
      · rintro ⟨w, rfl⟩
        exact ⟨w, rfl⟩
      · rintro ⟨w, hw⟩
        exact ⟨w, U.ι.isOpenEmbedding.injective hw⟩
    change Dense (Set.range j)
    rw [he]
    exact (show Dense (Set.range g) from g.denseRange).preimage U.ι.isOpenMap
  have := IsSchemeTheoreticallyDominant.of_isDominant j
  apply resolveLLP_of_comp j U.ι
  rw [hj]
  exact (Bridge434.fraction_llp Γ(X, ⊤) (FractionRing Γ(X, ⊤))).comp
    (IntegralLLP.of_isIso X.isoSpec.inv)

#print axioms ret_affine
end Positive
