import Mathlib

/-! Strict drop of transcendence degree along proper quotients. -/
namespace Q476.Algo

universe u

/-- A non-injective surjection from an affine domain lowers transcendence
    degree. If a lifted family were already a transcendence basis, every
    nonzero kernel element would divide a nonzero polynomial in that family. -/
theorem trdeg_drop_of_surjective {K A B : Type u} [Field K]
    [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [IsDomain B] [Algebra K B]
    (f : A →ₐ[K] B) (surj : Function.Surjective f) (noninj : ¬ Function.Injective f) :
    Algebra.trdeg K B < Algebra.trdeg K A := by
  apply lt_of_not_ge
  intro le
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' K B
  choose y hy using fun i => surj (x i)
  have composed : AlgebraicIndependent K (f ∘ y) := by
    rw [show f ∘ y = x from funext hy]
    exact hx.1
  have lifted : AlgebraicIndependent K y := composed.of_comp f
  have basis := lifted.isTranscendenceBasis_of_trdeg_le trdeg_lt_aleph0_of_finiteType
    (le.trans_eq hx.cardinalMk_eq_trdeg.symm)
  apply noninj
  apply (injective_iff_map_eq_zero f).mpr
  intro z hz
  by_contra ne
  obtain ⟨r, hr, s, hs⟩ :=
    (basis.isAlgebraic.1 z).exists_ne_zero_dvd (mem_nonZeroDivisors_of_ne_zero ne)
  change (r : A) = z * s at hs
  have zero : lifted.repr r = 0 := by
    apply composed.eq_zero_of_aeval_eq_zero
    refine (MvPolynomial.comp_aeval_apply y f (lifted.repr r)).symm.trans ?_
    rw [lifted.aeval_repr, hs, map_mul, hz, zero_mul]
  apply hr
  apply Subtype.ext
  change (r : A) = 0
  rw [← lifted.aeval_repr r, zero, map_zero]

/-- Strict containment of prime ideals reverses the dimension inequality
    for the corresponding affine cones. -/
theorem cone_drop {K : Type*} [Field K] {d : ℕ}
    (I J : Ideal (MvPolynomial (Fin d) K)) (hi : I.IsPrime) (hj : J.IsPrime) (h : I < J) :
    Algebra.trdeg K (MvPolynomial (Fin d) K ⧸ J) <
      Algebra.trdeg K (MvPolynomial (Fin d) K ⧸ I) := by
  let _ : I.IsPrime := hi
  let _ : J.IsPrime := hj
  refine trdeg_drop_of_surjective (Ideal.Quotient.factorₐ K h.le)
    (Ideal.Quotient.factor_surjective h.le) ?_
  intro inj
  apply not_le_of_gt h
  intro z hz
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply inj
  rw [map_zero, Ideal.Quotient.factorₐ_apply_mk]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hz

end Q476.Algo
