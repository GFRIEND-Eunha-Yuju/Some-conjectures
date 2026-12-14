import Q476.AlgoVerified
import Q476.ClosureComplete

/-! The degree used by the component algorithm is obtained by finite
search on the selected hypersurface section. -/

namespace Q476.Algo.Instance

open CurveBranchSearch

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] [Encodable K]
  {d : ℕ} (a : Instance K d)

def selectedBound (geom : a.GeometricInput) (possible : ∃ p, a.accept p = true) : ℕ :=
  a.curveBound (a.select possible).val geom (a.select possible).property

theorem selectedBound_spec (geom : a.GeometricInput) (possible : ∃ p, a.accept p = true) :
    HasCurveBound (a.exceptionalOver (a.select possible).val) (a.selectedBound geom possible) :=
  a.curveBound_spec (a.select possible).val geom (a.select possible).property

def solveGeometric (geom : a.GeometricInput)
    (agree : a.chartAgreement) (stable : a.chartStability)
    (start : DNF.Holds a.surface a.P.val)
    (f : NormalPoint K d → Option (NormalPoint K d)) (defined : OrbitDefined f a.P)
    (atlas : AtlasOnOrbit Subtype.val decode a.charts f a.P)
    (possible : a.ProperTarget → ∃ p, a.accept p = true)
    (v : Verifier (Closure.F K) d)
    (complete : ∀ h, a.CompleteOnBranches v (a.select (possible h)).val
      (a.selectedBound geom (possible h))) :
    {answer : List (ℕ × ℕ) // ∀ n, Covers answer n ↔
      ∃ Q, partialIterate f n a.P = some Q ∧
        ∀ p ∈ a.target.map PolyExpr.toMv, MvPolynomial.eval Q.val p = 0} :=
  a.solve_verified agree stable start f defined atlas possible
    (fun h => a.selectedBound geom (possible h))
    (fun h => a.selectedBound_spec geom (possible h)) v complete

end Q476.Algo.Instance
