import Mathlib

namespace Q478.External

open MvPolynomial

theorem homogeneous_projective_zero {L : Type} [Field L] (O : Subring L)
    {ι R : Type} [CommRing R] (φ : R →+* O) (x : ι → L) (y : ι → O) (t : L)
    (hy : ∀ i, (y i : L) = x i / t) (P : MvPolynomial ι R) (d : ℕ)
    (hP : P.IsHomogeneous d) (hz : P.eval₂ (O.subtype.comp φ) x = 0) :
    P.eval₂ φ y = 0 := by
  apply Subtype.ext
  change O.subtype (P.eval₂ φ y) = (0 : L)
  calc
    _ = P.eval₂ (O.subtype.comp φ) (fun i => (y i : L)) :=
      MvPolynomial.map_eval₂Hom φ y O.subtype P
    _ = P.eval₂ (O.subtype.comp φ) x * (t⁻¹) ^ d := by
      rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro s hs
      simp only [hy, div_eq_mul_inv, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum, ← hP.degree_eq_sum_deg_support hs, mul_assoc]
    _ = 0 := by rw [hz, zero_mul]

#print axioms homogeneous_projective_zero
end Q478.External
