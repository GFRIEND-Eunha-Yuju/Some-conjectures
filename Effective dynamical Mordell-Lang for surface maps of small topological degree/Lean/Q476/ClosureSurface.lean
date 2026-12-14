import Q476.Closure
import Q476.AlgoArithmetic
import Q476.AlgoLoci

/-! The test field and the iterated loci in the arithmetic solver are constructed
from the base field and the projective charts. -/
namespace Q476.Algo.ProjectiveInput

open scoped Q476.Algo.Zariski

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] [Encodable K] {d s : ℕ}
  (a : ProjectiveInput K d) (degree : DegreeInput)
  (associated : a.b = degree.δ ^ degree.step.val)
  (components : Fin s → DNF (Fin d) (Closure.F K))
  (loci : ProjectiveLoci (a.charts.map (mapChart (algebraMap K (Closure.F K)))) components)
  (certificate : degree.kernelGap a.b → a.Certificates degree.step.val
    (buildComponentLoci (algebraMap K (Closure.F K)) a.charts degree.step.val components loci))
  (f : NormalPoint K d → Option (NormalPoint K d)) (defined : OrbitDefined f a.P)
  (atlas : AtlasOnOrbit a.atlas.coords a.atlas.decode a.charts f a.P)
  (models : Models a
    (atlasOrbit_defined a.atlas.coords a.atlas.decode a.charts f a.P defined atlas)
    degree.step.val (componentTests (algebraMap K (Closure.F K)) a.charts degree.step.val components))

def solveClosure : List (ℕ × ℕ) :=
  models.solve (models.verified
    (buildComponentLoci (algebraMap K (Closure.F K)) a.charts degree.step.val components loci).geometry
    (certificate (degree.kernel_gap a.b associated)).graphs)

theorem solveClosure_correct
    (equations : List (MvPolynomial (Fin d) K)) (eqs : a.target.map PolyExpr.toMv = equations)
    (n : ℕ) :
    Covers (solveClosure a degree associated components loci certificate f defined atlas models) n ↔
      ∃ Q, partialIterate f n a.P = some Q ∧ ∀ p ∈ equations, MvPolynomial.eval Q.val p = 0 :=
  solve_arithmetic a degree associated
    (buildComponentLoci (algebraMap K (Closure.F K)) a.charts degree.step.val components loci)
    certificate f defined atlas models equations eqs n

end Q476.Algo.ProjectiveInput
