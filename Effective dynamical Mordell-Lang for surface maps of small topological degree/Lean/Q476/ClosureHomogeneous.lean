import Mathlib

namespace Q476.Algo

open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type*} [Field K] {d : ℕ}

/-- The homogeneous core of a minimal prime is a prime between the
original homogeneous ideal and the minimal prime. -/
theorem minimal_homogeneous (I J : Ideal (MvPolynomial (Fin d) K))
    (hi : I.IsHomogeneous (homogeneousSubmodule (Fin d) K))
    (hj : J ∈ I.minimalPrimes) :
    J.IsHomogeneous (homogeneousSubmodule (Fin d) K) := by
  rw [Ideal.IsHomogeneous.iff_eq]
  refine le_antisymm (J.toIdeal_homogeneousCore_le _) ?_
  refine hj.2 ⟨hj.1.1.homogeneousCore, ?_⟩
    (J.toIdeal_homogeneousCore_le (homogeneousSubmodule (Fin d) K))
  exact hi.toIdeal_homogeneousCore_eq_self.symm.trans_le (Ideal.homogeneousCore_mono _ hj.1.2)

theorem radical_homogeneous (I : Ideal (MvPolynomial (Fin d) K))
    (hi : I.IsHomogeneous (homogeneousSubmodule (Fin d) K)) :
    I.radical.IsHomogeneous (homogeneousSubmodule (Fin d) K) := by
  rw [← I.sInf_minimalPrimes]
  exact Ideal.IsHomogeneous.sInf fun J hj => minimal_homogeneous I J hi hj

end Q476.Algo
