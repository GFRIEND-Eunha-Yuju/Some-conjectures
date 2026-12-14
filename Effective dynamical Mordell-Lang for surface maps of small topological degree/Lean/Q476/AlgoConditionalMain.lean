import Q476.AlgoDynamical
import Q476.AlgoFromCone
import Q476.AlgoRawGrowth
import Q476.AlgoRawDominant
import Q476.AlgoEffective

namespace Q476.Algo.LocalCharts

open MvPolynomial
open CurveBranchSearch
open scoped Q476.Algo.Zariski
attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] [Encodable K] {d : Nat}
  (E : List (PolyExpr (Fin d) K)) (F : Fin d -> PolyExpr (Fin d) K)
  (h : InputValid E F) (table : Growth.RationalTable K) (P : NormalPoint K d)
  (target : List (PolyExpr (Fin d) K))

def solveEquations_from_cone
    (selfMap : PreservesSurface E F)
    (prime : (geometricIdeal E).IsPrime)
    (dimension : Algebra.trdeg (Closure.F K)
      (MvPolynomial (Fin d) (Closure.F K) ⧸ geometricIdeal E) = 3)
    (target_homogeneous : forall q, q ∈ target -> exists n, q.toMv.IsHomogeneous n)
    (legal : OrbitDefined (rationalStep E F h) P)
    (dominant : Dominant E F)
    (small : SmallTopologicalDegree E F)
    (covered : forall w : (rationalInstance E F h table P target).Dynamics,
      GeomReturnLocus.GraphCover (rationalInstance E F h table P target) w.sequence.step.val
        (w.sequence.δ ^ w.sequence.step.val))
    (v : Verifier (Closure.F K) d)
    (complete : CompleteOnCurves v) :
    {answer : List (Nat × Nat) // forall n, Covers answer n ↔
      exists Q, partialIterate (rationalStep E F h) n P = some Q ∧
        forall q, q ∈ target.map PolyExpr.toMv -> MvPolynomial.eval Q.val q = 0} := by
  refine solveEquations E F h table P target selfMap prime dimension target_homogeneous
    legal ?_ v complete
  let a := rationalInstance E F h table P target
  let geom : a.GeometricInput :=
    rationalInstance_geometricInput E F h table P target selfMap prime dimension
      target_homogeneous
  let agree : a.chartAgreement := rationalInstance_agreement E F h table P target
  let stable : a.chartStability := rationalInstance_stability E F h table P target selfMap
  let dom : a.Dominant := dominant_on_atlas E F h table P target dominant
  let I : Ideal (MvPolynomial (Fin d) (Closure.F K)) := geometricIdeal E
  let growth : a.SmallTopologicalDegree I := growth_on_atlas E F h table P target small
  have hom : I.IsHomogeneous (homogeneousSubmodule (Fin d) (Closure.F K)) :=
    geometricIdeal_homogeneous E F selfMap
  have locus : forall x : NormalPoint (Closure.F K) d,
      x ∈ geometricSurface (algebraMap K (Closure.F K)) a.surface ↔
        x.val ∈ zeroLocus (Closure.F K) I := by
    intro x
    simpa [a, I] using rationalInstance_locus E F h table P target x
  have dyn0 : Nonempty a.Dynamics :=
    a.dynamics_of_cone geom agree stable dom I hom dimension locus growth
  have dyn : a.HasCoveredDynamics := by
    obtain ⟨w⟩ := dyn0
    exact ⟨w, covered w⟩
  exact a.possible_of_dynamics geom agree stable dyn
end Q476.Algo.LocalCharts
