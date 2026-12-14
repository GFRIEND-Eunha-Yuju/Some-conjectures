import Q475.SupportProof
import Q475.AlgebraicDagger
import Q475.Perfect

namespace Q475
theorem dagger_unconditional
    {n : ℕ} (hn : 0 < n) (V : Set (Point n)) (hir : Irred V)
    (hfree : MultFree V) (hd : DimLE V n) (Λ : AddSubgroup (Fin n → ℂ))
    (hfg : Λ.FG) (halg : ∀ x ∈ Λ, ∀ i, IsAlgebraic ℚ (Complex.exp (x i))) :
    ¬ DenseGraph V Λ :=
  algebraicSupport_proved.dagger hn V hir hfree hd Λ hfg halg

theorem perfect_dagger_unconditional
    {n : ℕ} (hn : 0 < n) (V : Set (Point n)) (hV : PerfectRotund V)
    (Λ : AddSubgroup (Fin n → ℂ)) (hfg : Λ.FG)
    (halg : ∀ x ∈ Λ, ∀ i, IsAlgebraic ℚ (Complex.exp (x i))) : ¬ DenseGraph V Λ :=
  dagger_unconditional hn V hV.irred hV.multFree hV.dim Λ hfg halg

#print axioms dagger_unconditional
#print axioms perfect_dagger_unconditional
end Q475
