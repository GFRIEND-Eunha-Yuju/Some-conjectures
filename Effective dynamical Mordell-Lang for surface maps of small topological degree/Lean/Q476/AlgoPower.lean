import Q476.AlgoEffective
import Q476.GrowthPowerAnswer

/-! Power-basis specialization. Every field element stored in the input
is a tuple of rationals. -/

namespace Q476.Algo.LocalCharts

open Polynomial Growth Growth.StructureTable CurveBranchSearch

variable {n d : ℕ} (p : Fin (n+1) → ℚ)
  (hirr : Irreducible (X ^ (n+1) - ∑ i, C (p i) * X ^ i.val))
  (E : List (PolyExpr (Fin d) (PowerField p hirr)))
  (F : Fin d → PolyExpr (Fin d) (PowerField p hirr)) (h : InputValid E F)
  (P : Fin d → Fin (n+1) → ℚ) (hne : P ≠ 0)
  (target : List (PolyExpr (Fin d) (PowerField p hirr)))

def powerInstance : Instance (PowerField p hirr) d :=
  rationalInstance E F h (rationalTable (valid_power_table p hirr))
    (initialPoint (valid_power_table p hirr) P hne) target

def solvePower (selfMap : PreservesSurface E F)
    (prime : (geometricIdeal E).IsPrime)
    (dimension : Algebra.trdeg (Closure.F (PowerField p hirr))
      (MvPolynomial (Fin d) (Closure.F (PowerField p hirr)) ⧸ geometricIdeal E) = 3)
    (target_homogeneous : ∀ q ∈ target, ∃ m, q.toMv.IsHomogeneous m)
    (legal : OrbitDefined (rationalStep E F h) (initialPoint (valid_power_table p hirr) P hne))
    (possible : (powerInstance p hirr E F h P hne target).ProperTarget →
      ∃ c, (powerInstance p hirr E F h P hne target).accept c = true)
    (v : Verifier (Closure.F (PowerField p hirr)) d) (complete : CompleteOnCurves v) :
    {answer : List (ℕ × ℕ) // ∀ m, Covers answer m ↔
      ∃ Q, partialIterate (rationalStep E F h) m (initialPoint (valid_power_table p hirr) P hne) =
          some Q ∧ ∀ q ∈ target.map PolyExpr.toMv, MvPolynomial.eval Q.val q = 0} :=
  solveEquations E F h (rationalTable (valid_power_table p hirr))
    (initialPoint (valid_power_table p hirr) P hne) target selfMap prime dimension
    target_homogeneous legal possible v complete

end Q476.Algo.LocalCharts
