import Q476.ClosureReduction
import Q476.ClosureBound
import Q476.ClosurePure

namespace Q476.Algo.Instance
open MvPolynomial
open scoped Q476.Algo.Zariski
attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] [Encodable K] {d : ℕ}
  (a : Instance K d) (p : Proposal K d)

theorem curveBound_components (ha : a.GeometricInput) (hp : a.accept p = true) :
    HasCurveBound (a.exceptionalOver p) (a.curveBound p ha hp) ∧
      ∀ i, PrimeCurve (a.geometricBranches p (a.curveBound p ha hp) i) := by
  obtain ⟨_,dim,I,f,prime,tr,hn,hi,locus⟩ := a.section_data p ha hp
  letI : I.IsPrime := prime
  let J := I ⊔ Ideal.span {f}
  have red := findReduction_spec (a.exceptionalOver p) (a.reduction_halts p ha hp)
    (positive_vanishing _ (a.exceptional_normal p) J hi locus)
  exact curve_bound_of_reduction (a.exceptionalOver p) dim J hi locus
    (fun _ h => Closure.trdeg_minimal_hypersurface tr hn h) _ red (a.exceptional_normal p)

theorem curveBound_spec (ha : a.GeometricInput) (hp : a.accept p = true) :
    HasCurveBound (a.exceptionalOver p) (a.curveBound p ha hp) :=
  (a.curveBound_components p ha hp).1

theorem branch_prime (ha : a.GeometricInput) (hp : a.accept p = true) :
    ∀ i, ∃ J : Ideal (MvPolynomial (Fin d) (Closure.F K)), J.IsPrime ∧
      J.IsHomogeneous (homogeneousSubmodule (Fin d) (Closure.F K)) ∧
      Algebra.trdeg (Closure.F K) (MvPolynomial (Fin d) (Closure.F K) ⧸ J) = 2 ∧
      ∀ x : NormalPoint (Closure.F K) d,
        DNF.Holds (a.geometricBranches p (a.curveBound p ha hp) i) x.val ↔
          x.val ∈ zeroLocus (Closure.F K) J :=
  (a.curveBound_components p ha hp).2

end Q476.Algo.Instance
