import Q476.AlgoAutomatic
import Q476.AlgoInputGeometry
import Q476.AlgoReturnSelected

/-! From the equation list to arithmetic progressions. All geometric
arguments and the existence of a finite candidate belong to Prop. -/

namespace Q476.Algo

open CurveBranchSearch

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] [Encodable K] {d : ℕ}

namespace Instance

def solve_curves (a : Instance K d) (geom : a.GeometricInput)
    (agree : a.chartAgreement) (stable : a.chartStability)
    (start : DNF.Holds a.surface a.P.val)
    (f : NormalPoint K d → Option (NormalPoint K d)) (legal : OrbitDefined f a.P)
    (atlas : AtlasOnOrbit Subtype.val decode a.charts f a.P)
    (possible : a.ProperTarget → ∃ p, a.accept p = true)
    (v : Verifier (Closure.F K) d) (complete : CompleteOnCurves v) :
    {answer : List (ℕ × ℕ) // ∀ n, Covers answer n ↔
      ∃ Q, partialIterate f n a.P = some Q ∧
        ∀ p ∈ a.target.map PolyExpr.toMv, MvPolynomial.eval Q.val p = 0} := by
  refine a.solveGeometric geom agree stable start f legal atlas possible v (fun h => ?_)
  exact a.complete_of_curves (a.select (possible h)).val geom agree stable
    (a.select (possible h)).property _ (a.selectedBound_spec geom (possible h))
    (a.branch_prime _ geom (a.select (possible h)).property) v complete

end Instance

namespace LocalCharts

/-- The only extra computation supplied here is the uniform arithmetic
verifier for a periodic curve. No orbit-specific procedure is an input. -/
def solveEquations (E : List (PolyExpr (Fin d) K)) (F : Fin d → PolyExpr (Fin d) K)
    (h : InputValid E F) (table : Growth.RationalTable K) (P : NormalPoint K d)
    (target : List (PolyExpr (Fin d) K)) (selfMap : PreservesSurface E F)
    (prime : (geometricIdeal E).IsPrime)
    (dimension : Algebra.trdeg (Closure.F K)
      (MvPolynomial (Fin d) (Closure.F K) ⧸ geometricIdeal E) = 3)
    (target_homogeneous : ∀ q ∈ target, ∃ n, q.toMv.IsHomogeneous n)
    (legal : OrbitDefined (rationalStep E F h) P)
    (possible : (rationalInstance E F h table P target).ProperTarget →
      ∃ p, (rationalInstance E F h table P target).accept p = true)
    (v : Verifier (Closure.F K) d) (complete : CompleteOnCurves v) :
    {answer : List (ℕ × ℕ) // ∀ n, Covers answer n ↔
      ∃ Q, partialIterate (rationalStep E F h) n P = some Q ∧
        ∀ p ∈ target.map PolyExpr.toMv, MvPolynomial.eval Q.val p = 0} :=
  (rationalInstance E F h table P target).solve_curves
    (rationalInstance_geometricInput E F h table P target selfMap prime dimension target_homogeneous)
    (rationalInstance_agreement E F h table P target)
    (rationalInstance_stability E F h table P target selfMap)
    (rationalInstance_start E F h table P target legal)
    (rationalStep E F h) legal (rationalStep_atlas E F h P legal) possible v complete

end LocalCharts
end Q476.Algo
