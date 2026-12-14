import Q476.ClosureAssembly
import Q476.AlgoChecked

/-! Executable finite search and recovery of components, followed by the
orbit search. The full sequence of geometric degrees is absent from the input. -/

namespace Q476.Algo.Instance

open scoped Q476.Algo.Zariski

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] [Encodable K]
  {d : ℕ} (a : Instance K d)

/-- All parameters defining the height inequalities are computed from the
first accepted finite proposal. The existence proof carries no witness at run time. -/
def solve_selected (possible : ∃ p, a.accept p = true)
    (N : ℕ) (bound : HasCurveBound (a.exceptionalOver (a.select possible).val) N)
    (agree : a.chartAgreement) (stable : a.chartStability)
    (start : DNF.Holds a.surface a.P.val)
    (f : NormalPoint K d → Option (NormalPoint K d)) (defined : OrbitDefined f a.P)
    (atlas : AtlasOnOrbit Subtype.val decode a.charts f a.P)
    (checked : ProjectiveInput.Checked
      (a.accepted (a.select possible).val (a.select possible).property).input
      (atlasOrbit_defined Subtype.val decode a.charts f a.P defined atlas)
      (a.select possible).val.step
      (componentTests (algebraMap K (Closure.F K)) a.charts (a.select possible).val.step
        (a.geometricBranches (a.select possible).val N))) :
    {answer : List (ℕ × ℕ) // ∀ n, Covers answer n ↔
      ∃ Q, partialIterate f n a.P = some Q ∧
        ∀ p ∈ a.target.map PolyExpr.toMv, MvPolynomial.eval Q.val p = 0} := by
  have graphs := (a.branchCertificates (a.select possible).val N bound agree stable
    (a.select possible).property start).graphs
  have positive := ((a.accept_iff (a.select possible).val).mp (a.select possible).property).1
  exact checked.answer _ graphs positive f defined atlas

end Q476.Algo.Instance
