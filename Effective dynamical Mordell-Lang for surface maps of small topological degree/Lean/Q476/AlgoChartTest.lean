import Q476.AlgoLocalCharts
import Q476.GeometricFormula

namespace Q476.Algo.LocalCharts

variable {K R : Type*} [Field K] [DecidableEq K] [CharZero K] [Encodable K]
  [CommRing R] {d : ℕ}

variable (E : List (PolyExpr (Fin d) K)) (F : Fin d → PolyExpr (Fin d) K)

def vanishes (P : PolyExpr (Fin d) K) : Bool :=
  decide (GeometricSearch.feasible (GeometricSearch.constraints ⟨E, [P]⟩) ≠ true)

def minor (G : Fin d → PolyExpr (Fin d) K) (i j : Fin d) : PolyExpr (Fin d) K :=
  .add (.mul (G i) (F j)) (.mul (.const (-1)) (.mul (G j) (F i)))

def check (G : Fin d → PolyExpr (Fin d) K) : Bool :=
  decide (∀ i j : Fin d, vanishes E (minor F G i j) = true)

/-- Equality to zero in the coordinate ring is tested on the geometric affine cone. -/
def Presentation (π : MvPolynomial (Fin d) K →+* R) : Prop :=
  ∀ P, π P = 0 ↔ ∀ x : Fin d → AlgebraicClosure K,
    (∀ e ∈ E, MvPolynomial.aeval x e.toMv = 0) → MvPolynomial.aeval x P = 0

variable (π : MvPolynomial (Fin d) K →+* R) (present : Presentation E π)
include present

theorem vanishes_iff (P : PolyExpr (Fin d) K) : vanishes E P = true ↔ π P.toMv = 0 := by
  rw [vanishes, decide_eq_true_eq, Ne, GeometricSearch.clause_iff (L := AlgebraicClosure K),
    present P.toMv]
  constructor
  · intro h x hx
    by_contra hn
    apply h
    refine ⟨x, hx, ?_⟩
    intro q hq
    have eq : q = P := List.mem_singleton.mp hq
    exact eq.symm ▸ hn
  · rintro h ⟨x, hx, hn⟩
    exact hn P (List.mem_singleton.mpr rfl) (h x hx)

theorem check_iff (G : Fin d → PolyExpr (Fin d) K) :
    check E F G = true ↔ Cross (classes π F) (classes π G) := by
  rw [check, decide_eq_true_eq]
  unfold Cross
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [vanishes_iff E π present]
  simp only [minor, PolyExpr.toMv, map_sub, map_mul, map_neg, map_one,
    neg_one_mul, ← sub_eq_add_neg, sub_eq_zero, classes]

end Q476.Algo.LocalCharts
