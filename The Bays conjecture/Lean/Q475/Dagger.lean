import Q475.Main
import Q475Baker

namespace Q475

/-- The strengthened all-dimensional statement with Baker proved in Lean. -/
theorem dagger (HL : LaurentLog) (HC : LaurentConstant)
    {n : ℕ} (hn : 0 < n) (V : Set (Point n)) (hir : Irred V)
    (hfree : MultFree V) (hd : DimLE V n) (Λ : AddSubgroup (Fin n → ℂ))
    (hfg : Λ.FG) (halg : ∀ x ∈ Λ, ∀ i, IsAlgebraic ℚ (Complex.exp (x i))) :
    ¬ DenseGraph V Λ :=
  bays_dagger baker_checked HL HC hn V hir hfree hd Λ hfg halg

end Q475
