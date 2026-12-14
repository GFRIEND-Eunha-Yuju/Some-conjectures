import Q476.AlgoVerified
import Q476.AlgoRationalCone

/-! Run the finite search on a rational tuple and the equations of its
source, with no precomputed atlas and no tabulation of orbit values. -/

namespace Q476.Algo.LocalCharts

open CurveBranchSearch

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] [Encodable K] {d : ℕ}
  (E : List (PolyExpr (Fin d) K)) (F : Fin d → PolyExpr (Fin d) K)
  (h : InputValid E F) (table : Growth.RationalTable K) (P : NormalPoint K d)
  (target : List (PolyExpr (Fin d) K))

def solveRational (selfMap : PreservesSurface E F)
    (legal : OrbitDefined (rationalStep E F h) P)
    (possible : (rationalInstance E F h table P target).ProperTarget →
      ∃ p, (rationalInstance E F h table P target).accept p = true)
    (N : (rationalInstance E F h table P target).ProperTarget → ℕ)
    (bound : ∀ hp, HasCurveBound ((rationalInstance E F h table P target).exceptionalOver
      ((rationalInstance E F h table P target).select (possible hp)).val) (N hp))
    (v : Verifier (Closure.F K) d)
    (complete : ∀ hp, (rationalInstance E F h table P target).CompleteOnBranches v
      ((rationalInstance E F h table P target).select (possible hp)).val (N hp)) :
    {answer : List (ℕ × ℕ) // ∀ n, Covers answer n ↔
      ∃ Q, partialIterate (rationalStep E F h) n P = some Q ∧
        ∀ p ∈ target.map PolyExpr.toMv, MvPolynomial.eval Q.val p = 0} :=
  (rationalInstance E F h table P target).solve_verified
    (rationalInstance_agreement E F h table P target)
    (rationalInstance_stability E F h table P target selfMap)
    (rationalInstance_start E F h table P target legal)
    (rationalStep E F h) legal (rationalStep_atlas E F h P legal)
    possible N bound v complete

end Q476.Algo.LocalCharts
