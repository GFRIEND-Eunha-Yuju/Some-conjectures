import Q476.Closure
import Q476.ClosureExceptional
import Q476.AlgoAccepted

namespace Q476.Algo.Instance

open MvPolynomial TopologicalSpace
open scoped Q476.Algo.Zariski
attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] [Encodable K]
  {d : ℕ} (a : Instance K d)

structure GeometricInput : Prop where
  normal : ∀ x : Fin d → Closure.F K,
    DNF.Holds (DNF.baseChange (algebraMap K (Closure.F K)) a.surface) x →
      ∃ i : Fin d, x i = 1 ∧ ∀ j < i, x j = 0
  target : ∀ q ∈ a.target, ∃ n : ℕ, q.toMv.IsHomogeneous n
  closed : IsClosed (geometricSurface (algebraMap K (Closure.F K)) a.surface)
  irreducible : IrreducibleSpace (geometricSurface (algebraMap K (Closure.F K)) a.surface)
  dim : topologicalKrullDim (geometricSurface (algebraMap K (Closure.F K)) a.surface) ≤ 2
  cone : ∃ I : Ideal (MvPolynomial (Fin d) (Closure.F K)), I.IsPrime ∧
    I.IsHomogeneous (homogeneousSubmodule (Fin d) (Closure.F K)) ∧
    Algebra.trdeg (Closure.F K) (MvPolynomial (Fin d) (Closure.F K) ⧸ I) = 3 ∧
    ∀ x : NormalPoint (Closure.F K) d,
      x ∈ geometricSurface (algebraMap K (Closure.F K)) a.surface ↔
      x.val ∈ zeroLocus (Closure.F K) I

end Q476.Algo.Instance
