import Q476.AlgoWhole
import Q476.CurveBranchSearch

/-! Supply periodic returns by the arithmetic branch verifier, without
passing a model of the normalization or a hitting-time oracle. -/

namespace Q476.Algo.Instance

open CurveBranchSearch
open scoped Q476.Algo.Zariski

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] [Encodable K]
  {d : ℕ} (a : Instance K d)

def CompleteOnBranches (v : Verifier (Closure.F K) d) (p : Proposal K d) (N : ℕ) : Prop :=
  ∀ c j, 0 < j →
    (componentTests (algebraMap K (Closure.F K)) a.charts p.step
      (a.geometricBranches p N)).positivePeriodic c j = true →
    ∀ r < j, v.Complete a.geometricCharts (p.step * j) (p.step * r)
      (a.geometricBranches p N c) (equations (algebraMap K (Closure.F K)) a.target)

def solve_verified (agree : a.chartAgreement) (stable : a.chartStability)
    (start : DNF.Holds a.surface a.P.val)
    (f : NormalPoint K d → Option (NormalPoint K d)) (defined : OrbitDefined f a.P)
    (atlas : AtlasOnOrbit Subtype.val decode a.charts f a.P)
    (possible : a.ProperTarget → ∃ p, a.accept p = true)
    (N : a.ProperTarget → ℕ)
    (bound : ∀ h, HasCurveBound (a.exceptionalOver (a.select (possible h)).val) (N h))
    (v : Verifier (Closure.F K) d)
    (complete : ∀ h, a.CompleteOnBranches v (a.select (possible h)).val (N h)) :
    {answer : List (ℕ × ℕ) // ∀ n, Covers answer n ↔
      ∃ Q, partialIterate f n a.P = some Q ∧
        ∀ p ∈ a.target.map PolyExpr.toMv, MvPolynomial.eval Q.val p = 0} := by
  refine a.solve agree stable start f defined atlas possible N bound (fun h => ?_)
  exact ⟨CurveBranchSearch.returns
    (a.accepted (a.select (possible h)).val (a.select (possible h)).property).input
    (atlasOrbit_defined Subtype.val decode a.charts f a.P defined atlas)
    (a.select (possible h)).val.step (algebraMap K (Closure.F K))
    (a.geometricBranches (a.select (possible h)).val (N h)) v (complete h), fun _ => rfl⟩

end Q476.Algo.Instance
