import Q476.AlgoRawLimit
import Q476.GeomDynamicsCover
import Q476.GeomSmoothTransfer

namespace Q476.Algo.LocalCharts
open MvPolynomial CurveBranchSearch
open scoped Q476.Algo.Zariski

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] [Encodable K] {d : ℕ}
    (E : List (PolyExpr (Fin d) K)) (F : Fin d → PolyExpr (Fin d) K)
    (h : InputValid E F) (table : Growth.RationalTable K) (P : NormalPoint K d)
    (target : List (PolyExpr (Fin d) K))

def SmoothSurface (eqs : List (PolyExpr (Fin d) K)) : Prop :=
  GeomSmoothTransfer.Smooth {x : NormalPoint (Closure.F K) d |
    ∀ q ∈ eqs, aeval x.val q.toMv = 0}

set_option maxHeartbeats 800000 in
theorem surface_search (selfMap : PreservesSurface E F)
    (prime : (geometricIdeal E).IsPrime)
    (dimension : Algebra.trdeg (Closure.F K)
      (MvPolynomial (Fin d) (Closure.F K) ⧸ geometricIdeal E) = 3)
    (smooth : SmoothSurface E) (dominant : Dominant E F) (gap : RawDegreeGap E F)
    (target_homogeneous : ∀ q ∈ target, ∃ n, q.toMv.IsHomogeneous n) :
    (rationalInstance E F h table P target).ProperTarget →
      ∃ p, (rationalInstance E F h table P target).accept p = true := by
  let a := rationalInstance E F h table P target
  have geom := rationalInstance_geometricInput E F h table P target selfMap prime dimension
    target_homogeneous
  have agree := rationalInstance_agreement E F h table P target
  have stable := rationalInstance_stability E F h table P target selfMap
  obtain ⟨w⟩ := dynamics_of_gap E F h table P target selfMap dimension target_homogeneous
    dominant gap
  have eq : GeomCoverCore.surface a = {x : NormalPoint (Closure.F K) d |
      ∀ q ∈ E, aeval x.val q.toMv = 0} :=
    Set.ext (rationalInstance_surface E F h table P target)
  refine GeomDynamicsCover.possible a geom agree stable ?_ w
  rw [eq]
  exact GeomSmoothTransfer.local_valuation _ smooth

def solveSmooth (selfMap : PreservesSurface E F)
    (prime : (geometricIdeal E).IsPrime)
    (dimension : Algebra.trdeg (Closure.F K)
      (MvPolynomial (Fin d) (Closure.F K) ⧸ geometricIdeal E) = 3)
    (smooth : SmoothSurface E) (dominant : Dominant E F) (gap : RawDegreeGap E F)
    (target_homogeneous : ∀ q ∈ target, ∃ n, q.toMv.IsHomogeneous n)
    (legal : OrbitDefined (rationalStep E F h) P)
    (v : Verifier (Closure.F K) d) (complete : CompleteOnCurves v) :
    {answer : List (ℕ × ℕ) // ∀ n, Covers answer n ↔
      ∃ Q, partialIterate (rationalStep E F h) n P = some Q ∧
        ∀ q ∈ target.map PolyExpr.toMv, MvPolynomial.eval Q.val q = 0} :=
  solveEquations E F h table P target selfMap prime dimension target_homogeneous legal
    (surface_search E F h table P target selfMap prime dimension smooth dominant gap
      target_homogeneous) v complete

end Q476.Algo.LocalCharts
