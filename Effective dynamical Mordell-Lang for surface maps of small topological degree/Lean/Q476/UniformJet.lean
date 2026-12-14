import Q476.UniformOrder
import Q476.AlgoJetEquations

namespace Q476.Algo.LocalCharts
open MvPolynomial

/-- The same order tests local regularity at every geometric point.
    In particular it can be found by searching finite equation systems. -/
theorem uniform_denominator {K : Type*} [Field K] (L : Type*) [Field L] [Algebra K L]
    {d : ℕ} (E : List (PolyExpr (Fin d) K)) (F : Fin d → PolyExpr (Fin d) K) :
    ∃ N : ℕ, ∀ x : Fin d → L, ∀ j, Jet E F N x j →
      ∃ v : MvPolynomial (Fin d) K, aeval x v ≠ 0 ∧
        ∀ i, v * (F i).toMv ∈ Ideal.span (insert (F j).toMv (PolyExpr.toMv '' {q | q ∈ E})) := by
  classical
  apply uniform_of_transfer E F
  intro x j N h
  apply (jet_iff E F N _ j).mpr
  apply LimitField.exists_system
  exact h.mono fun n hn => (jet_iff E F N _ j).mp hn

end Q476.Algo.LocalCharts

