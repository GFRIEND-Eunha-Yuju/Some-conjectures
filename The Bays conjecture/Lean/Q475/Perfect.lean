import Q475.RankBound
import Q475.SEACBase
import Q475.Stabilizer

namespace Q475

theorem perfect_dagger (HL : LaurentLog) (HC : LaurentConstant)
    {n : ℕ} (hn : 0 < n) (V : Set (Point n)) (hV : PerfectRotund V)
    (Λ : AddSubgroup (Fin n → ℂ)) (hfg : Λ.FG)
    (halg : ∀ x ∈ Λ, ∀ i, IsAlgebraic ℚ (Complex.exp (x i))) : ¬ DenseGraph V Λ :=
  dagger HL HC hn V hV.irred hV.multFree hV.dim Λ hfg halg

theorem perfect_finite_rank (HL : LaurentLog) (HC : LaurentConstant) (HG : Gunaydin)
    (hdiv : FunctionFieldDivisors) {n : ℕ} (hn : 0 < n) (V : Set (Point n))
    (hV : PerfectRotund V) (Γ : Submodule ℚ ℂ) (hΓ : Γ.FG) :
    ¬ DenseGraph V (graphPower Γ) :=
  finite_rank_bound HL HC HG hdiv hn V hV.toric hV.closed hV.irred hV.multFree hV.dim
    (strictRotund_stabilizer_finite hn V hV.toric hV.closed hV.irred hV.addFree hV.dim hV.strict) Γ hΓ

#print axioms perfect_dagger
#print axioms perfect_finite_rank
end Q475
