import Q475.FiniteRank
import Q475.WronskianDerivation

namespace Q475

def graphPower {n : ℕ} (Γ : Submodule ℚ ℂ) : AddSubgroup (Fin n → ℂ) where
  carrier := {x | ∀ i, x i ∈ Γ}
  zero_mem' := fun _ => Γ.zero_mem
  add_mem' := fun hx hy i => Γ.add_mem (hx i) (hy i)
  neg_mem' := fun hx i => Γ.neg_mem (hx i)

theorem finite_rank_bound (HL : LaurentLog) (HC : LaurentConstant) (HG : Gunaydin)
    (hdiv : FunctionFieldDivisors) {n : ℕ} (hn : 0 < n)
    (V : Set (Point n)) (ht : Toric V) (hc : TorusClosed V)
    (hir : Irred V) (hfree : MultFree V) (hd : DimLE V n)
    (hs : (pureStabilizer V).Finite) (Γ : Submodule ℚ ℂ) (hΓ : Γ.FG) :
    ¬ DenseGraph V (graphPower Γ) :=
  finite_rank HL HC HG hdiv functionFieldDerivations hn V ht hc hir hfree hd hs
    (graphPower Γ) Γ hΓ (fun _ hx => hx)

#print axioms finite_rank_bound
end Q475
