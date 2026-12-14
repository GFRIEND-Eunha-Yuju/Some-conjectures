import Q476.AlgoSurfaceGrowth
import Q476.CurveUnifiedComplete

namespace Q476.Algo.LocalCharts
open Polynomial Growth Growth.StructureTable CurveBranchSearch

theorem closure_algebraic (K : Type*) [Field K] [NumberField K] [DecidableEq K] [Encodable K] :
    Algebra.IsAlgebraic ℚ (Closure.F K) :=
  Algebra.IsAlgebraic.trans ℚ K (Closure.F K)

variable {n d : ℕ} (p : Fin (n+1) → ℚ)
  (hirr : Irreducible (X ^ (n+1) - ∑ i, C (p i) * X ^ i.val))
  (E : List (PolyExpr (Fin d) (PowerField p hirr)))
  (F : Fin d → PolyExpr (Fin d) (PowerField p hirr)) (h : InputValid E F)
  (P : Fin d → Fin (n+1) → ℚ) (hne : P ≠ 0)
  (target : List (PolyExpr (Fin d) (PowerField p hirr)))

def solvePowerSmooth (selfMap : PreservesSurface E F)
    (prime : (geometricIdeal E).IsPrime)
    (dimension : Algebra.trdeg (Closure.F (PowerField p hirr))
      (MvPolynomial (Fin d) (Closure.F (PowerField p hirr)) ⧸ geometricIdeal E) = 3)
    (smooth : SmoothSurface E) (dominant : Dominant E F) (gap : RawDegreeGap E F)
    (target_homogeneous : ∀ q ∈ target, ∃ m, q.toMv.IsHomogeneous m)
    (legal : OrbitDefined (rationalStep E F h) (initialPoint (valid_power_table p hirr) P hne))
    (code : Closure.F (PowerField p hirr) → ℕ)
    (error : WeierstrassCurve (Closure.F (PowerField p hirr)) → ℕ)
    (accurate : CurveEllipticEscape.Accurate code error)
    (expanding : Verifier (Closure.F (PowerField p hirr)) d)
    (proper : CurveUnified.OnProperEmbeddings expanding) :
    {answer : List (ℕ × ℕ) // ∀ m, Covers answer m ↔
      ∃ Q, partialIterate (rationalStep E F h) m (initialPoint (valid_power_table p hirr) P hne) =
          some Q ∧ ∀ q ∈ target.map PolyExpr.toMv, MvPolynomial.eval Q.val q = 0} := by
  letI := closure_algebraic (PowerField p hirr)
  refine solveSmooth E F h (rationalTable (valid_power_table p hirr))
    (initialPoint (valid_power_table p hirr) P hne) target selfMap prime dimension smooth
    dominant gap target_homogeneous legal (CurveUnified.verifier code error accurate expanding) ?_

  exact CurveUnified.complete code error accurate expanding proper

end Q476.Algo.LocalCharts

