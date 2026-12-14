import Q476.AlgoMonomialBasis

/-! Local division to order N. The auxiliary variables encode multipliers,
one coefficient for each monomial of degree strictly below N. -/

namespace Q476.Algo.LocalCharts

open MvPolynomial

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {d : ℕ}

def Jet (E : List (PolyExpr (Fin d) K)) (F : Fin d → PolyExpr (Fin d) K)
    (N : ℕ) (x : Fin d → L) (j : Fin d) : Prop :=
  ∀ i, MvPolynomial.map (algebraMap K L) (F i).toMv ∈
    Ideal.span (Set.range fun k : Fin (F j :: E).length =>
      MvPolynomial.map (algebraMap K L) ((F j :: E).get k).toMv) ⊔
    (RingHom.ker (MvPolynomial.eval x)) ^ N

def jetIndices (d N : ℕ) : List (Fin d → ℕ) :=
  (List.range N).flatMap (MonomialEnumeration.rows d)

abbrev JetVars (d l N : ℕ) :=
  Fin d × Fin (l + 1) × Fin (jetIndices d N).length

theorem mem_jetIndices (N : ℕ) (a : Fin d → ℕ) :
    a ∈ jetIndices d N ↔ (∑ i, a i) < N := by
  simp [jetIndices, MonomialEnumeration.mem_rows]

end Q476.Algo.LocalCharts
