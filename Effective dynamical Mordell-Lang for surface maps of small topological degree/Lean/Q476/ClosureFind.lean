import Q476.ClosureSearch
import Q476.ClosurePencil

/-! Termination of the two-form search on closed sets of dimension at most one. -/

namespace Q476.Algo

open MvPolynomial GeomPencil TopologicalSpace
open scoped Q476.Algo.Zariski

attribute [local instance] MvPolynomial.gradedAlgebra

theorem exists_reduction {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {d : ℕ}
    (I : Ideal (MvPolynomial (Fin d) K))
    (hi : I.IsHomogeneous (homogeneousSubmodule (Fin d) K))
    (Z : Set (NormalPoint K d)) (closed : IsClosed Z) (dim : topologicalKrullDim Z ≤ 1)
    (locus : ∀ z : NormalPoint K d, z ∈ Z ↔ z.val ∈ zeroLocus K I) :
    ∃ r, ReductionStep I r := by
  obtain ⟨L, M, noBase⟩ := exists_basefree_pair Z closed dim
  obtain ⟨r, hr⟩ := GeomPencilMonic.pow_le_of_zeroLocus _
    (normal_pencil_zero_locus Z I hi locus L M noBase)
  refine ⟨r, linearPolynomial L, linearPolynomial M, homogeneous_linearPolynomial L,
    homogeneous_linearPolynomial M, ?_⟩
  exact GeomPencilSlice.slice I (linearPolynomial L) (linearPolynomial M) r
    (fun _ h n => homogeneousComponent_mem_of_mem hi h n)
    (homogeneous_linearPolynomial L) (homogeneous_linearPolynomial M) hr r le_rfl

end Q476.Algo
