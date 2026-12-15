import Mathlib.AlgebraicGeometry.Morphisms.Etale

open CategoryTheory AlgebraicGeometry

namespace Positive

theorem ret_aff_etale {B N : Scheme.{0}} [IsAffine B] [IsAffine N] (q : B ⟶ N)
    (h : letI := q.appTop.hom.toAlgebra
         Algebra.Etale Γ(N, ⊤) Γ(B, ⊤)) : Etale q := by
  rw [HasRingHomProperty.iff_of_isAffine (P := @Etale)]
  exact h

end Positive
