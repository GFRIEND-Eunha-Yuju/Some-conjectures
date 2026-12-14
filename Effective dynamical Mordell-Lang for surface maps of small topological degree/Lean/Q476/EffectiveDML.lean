import Q476.AlgoTrajectory
import Q476.AlgoPowerSmooth
import Q476.CurveTotal

/-! Effective dynamical Mordell–Lang for surfaces of small topological degree.
The input field is given by a monic irreducible polynomial over the rationals.
The trajectory is existentially quantified in Prop. Only finite data survive erasure. -/

namespace Q476.Algo.LocalCharts
open Polynomial Growth Growth.StructureTable

variable {n d : ℕ} (p : Fin (n+1) → ℚ)
  (hirr : Irreducible (X ^ (n+1) - ∑ i, C (p i) * X ^ i.val))
  (E : List (PolyExpr (Fin d) (PowerField p hirr)))
  (F : Fin d → PolyExpr (Fin d) (PowerField p hirr))
  (P : Fin d → Fin (n+1) → ℚ) (hne : P ≠ 0)
  (target : List (PolyExpr (Fin d) (PowerField p hirr)))
  (h : InputValid E F)
  (selfMap : PreservesSurface E F)
  (prime : (geometricIdeal E).IsPrime)
  (dimension : Algebra.trdeg (Closure.F (PowerField p hirr))
    (MvPolynomial (Fin d) (Closure.F (PowerField p hirr)) ⧸ geometricIdeal E) = 3)
  (smooth : SmoothSurface E) (dominant : Dominant E F) (gap : RawDegreeGap E F)
  (target_homogeneous : ∀ q ∈ target, ∃ m, q.toMv.IsHomogeneous m)
  (legal : ∃ x, Trajectory E F (initialPoint (valid_power_table p hirr) P hne) x)

set_option maxHeartbeats 800000 in
def effectiveDML : List (ℕ × ℕ) := by
  letI := closure_algebraic (PowerField p hirr)
  exact (solveSmooth E F h (rationalTable (valid_power_table p hirr))
    (initialPoint (valid_power_table p hirr) P hne) target selfMap prime dimension smooth
    dominant gap target_homogeneous ((trajectory_iff E F h _).mp legal)
    CurveTotal.verifier CurveTotal.complete).val

set_option maxHeartbeats 800000 in
theorem effectiveDML_correct
    (x : ℕ → NormalPoint (PowerField p hirr) d)
    (hx : Trajectory E F (initialPoint (valid_power_table p hirr) P hne) x)
    (m : ℕ) :
    (∃ a ∈ effectiveDML p hirr E F P hne target h selfMap prime dimension smooth
        dominant gap target_homogeneous legal, ∃ t : ℕ, m = a.1 + a.2 * t) ↔
      ∀ q ∈ target, MvPolynomial.eval (x m).val q.toMv = 0 := by
  letI := closure_algebraic (PowerField p hirr)
  exact ((solveSmooth E F h (rationalTable (valid_power_table p hirr))
    (initialPoint (valid_power_table p hirr) P hne) target selfMap prime dimension smooth
    dominant gap target_homogeneous ((trajectory_iff E F h _).mp legal)
    CurveTotal.verifier CurveTotal.complete).property m).trans (hits_iff E F h _ x hx target m)

end Q476.Algo.LocalCharts
