import JacReduced

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta MvPolynomial

namespace Bridge434.Jac

/-- Over a reduced patch one algebraically closed test field suffices to
recover the full ideal of coordinate relations. -/
theorem radical_eq_patch_ideal {X : Scheme.{0}} [AlgebraicGeometry.IsReduced X]
    {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    {π : X ⟶ Sp k} (P : Patch π) (I : Ideal (MvPolynomial (Fin P.n) k))
    (h : ∀ z : Fin P.n → Ω, z ∈ zeroLocus Ω I ↔
      ∃ x : X.pt Ω, π.pt x = Sp.pt (algebraMap k Ω) ∧ x.support ∈ P.U ∧ P.ev x = z) :
    I.radical = P.ideal := by
  have hv : vanishingIdeal k (zeroLocus Ω I) = P.ideal := by
    apply le_antisymm
    · intro p hp
      apply mem_patch_ideal_of_geometric (Ω := Ω) P p
      intro x hx hu
      exact (mem_vanishingIdeal_iff.mp hp) (P.ev x) ((h _).mpr ⟨x, hx, hu, rfl⟩)
    · intro p hp
      apply mem_vanishingIdeal_iff.mpr
      intro z hz
      exact ((P.ideal_le_ker_iff z).mpr ((h z).mp hz)) hp
  rwa [vanishingIdeal_zeroLocus_eq_radical] at hv

end Bridge434.Jac
