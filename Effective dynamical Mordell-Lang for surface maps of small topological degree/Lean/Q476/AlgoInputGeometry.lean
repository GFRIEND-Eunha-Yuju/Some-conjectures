import Q476.AlgoRationalCone
import Q476.ConeSurface

namespace Q476.Algo.LocalCharts

open MvPolynomial
open scoped Q476.Algo.Zariski

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] [Encodable K] {d : ℕ}
  (E : List (PolyExpr (Fin d) K)) (F : Fin d → PolyExpr (Fin d) K)
  (h : InputValid E F) (table : Growth.RationalTable K) (P : NormalPoint K d)
  (target : List (PolyExpr (Fin d) K))

theorem rationalInstance_geometricInput (selfMap : PreservesSurface E F)
    (prime : (geometricIdeal E).IsPrime)
    (dimension : Algebra.trdeg (Closure.F K)
      (MvPolynomial (Fin d) (Closure.F K) ⧸ geometricIdeal E) = 3)
    (target_homogeneous : ∀ q ∈ target, ∃ n, q.toMv.IsHomogeneous n) :
    (rationalInstance E F h table P target).GeometricInput := by
  have locus := rationalInstance_locus E F h table P target
  have homogeneous := geometricIdeal_homogeneous E F selfMap
  obtain ⟨closed, irreducible, dim⟩ :=
    cone_surface _ (geometricIdeal E) prime homogeneous dimension locus
  exact ⟨rationalInstance_normal E F h table P target, target_homogeneous,
    closed, irreducible, dim, geometricIdeal E, prime, homogeneous, dimension, locus⟩

end Q476.Algo.LocalCharts
