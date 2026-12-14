import Mathlib

namespace Q476.Growth

open NumberField

variable {K ι : Type*} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]

/-- The absolute norm is the index of the ideal lattice, computed in integral bases. -/
theorem ideal_absNorm_eq_det (b : Module.Basis ι ℤ (𝓞 K)) (I : Ideal (𝓞 K))
    (bI : Module.Basis ι ℤ I) :
    Ideal.absNorm I = (b.det ((↑) ∘ bI)).natAbs :=
  (Ideal.natAbs_det_basis_change b I bI).symm

/-- Column j lists the coordinates of the j-th ideal basis element in the ambient basis. -/
theorem ideal_absNorm_eq_matrix_det (b : Module.Basis ι ℤ (𝓞 K)) (I : Ideal (𝓞 K))
    (bI : Module.Basis ι ℤ I) :
    Ideal.absNorm I = (b.toMatrix ((↑) ∘ bI)).det.natAbs := by
  rw [ideal_absNorm_eq_det b I bI, b.det_apply]

end Q476.Growth
