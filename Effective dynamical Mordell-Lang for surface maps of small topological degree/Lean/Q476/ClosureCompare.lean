import Q476.ClosureRoots
import Q476.ClosureGreedy
import Q476.ClosureQuot

/-! A finitely consistent sequence of choices decides equality on expressions.
Actual points of the algebraic closure occur only in proofs. -/
namespace Q476.Algo.Closure
open Filter MvPolynomial

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] [Encodable K]

def same (p q : PolyExpr ℕ K) : Bool :=
  checkZero (equation K) (.add p (.mul (.const (-1)) q))

theorem comparisons (K : Type*) [Field K] [CharZero K] [DecidableEq K] [Encodable K] :
    ∃ x : ℕ → ℕ → AlgebraicClosure K,
      (∀ n i, aeval (x n) (equation K i).toMv = 0) ∧
      ∀ p q : PolyExpr ℕ K, ∀ᶠ n in atTop, (same p q = true ↔
        aeval (x n) p.toMv = aeval (x n) q.toMv) := by
  obtain ⟨x,hx,hs⟩ := consistent (L := AlgebraicClosure K) (equation K)
    (extend_equations (K := K))
  refine ⟨x, hx, fun p q => ?_⟩
  filter_upwards [hs (.add p (.mul (.const (-1)) q))] with n hn
  simpa only [same, PolyExpr.toMv, map_add, map_mul, aeval_C, map_neg, map_one,
    neg_one_mul, ← sub_eq_add_neg, map_sub, sub_eq_zero] using hn

theorem same_equiv (K : Type*) [Field K] [CharZero K] [DecidableEq K] [Encodable K] :
    Equivalence (fun p q : PolyExpr ℕ K => same p q = true) := by
  obtain ⟨x, _, hx⟩ := comparisons K
  constructor
  · intro p
    obtain ⟨n, hn⟩ := (hx p p).exists
    exact hn.mpr rfl
  · intro p q hpq
    obtain ⟨n, h₁, h₂⟩ := ((hx p q).and (hx q p)).exists
    exact h₂.mpr (h₁.mp hpq).symm
  · intro p q r hpq hqr
    obtain ⟨n, h₁, h₂, h₃⟩ := ((hx p q).and ((hx q r).and (hx p r))).exists
    exact h₃.mpr ((h₁.mp hpq).trans (h₂.mp hqr))

/-- The carrier consists of least codes for eventual equality classes. -/
def F (K : Type*) [Field K] [CharZero K] [DecidableEq K] [Encodable K] :=
  Normal same (same_equiv K)

instance : DecidableEq (F K) := inferInstanceAs (DecidableEq (Normal same (same_equiv K)))
instance : Encodable (F K) := inferInstanceAs (Encodable (Normal same (same_equiv K)))

def mk (p : PolyExpr ℕ K) : F K := norm same (same_equiv K) p
def term (a : F K) : PolyExpr ℕ K := reprTerm (r := same) (hr := same_equiv K) a

@[simp] theorem mk_term (a : F K) : mk (term a) = a := norm_reprTerm a

theorem mk_surjective : Function.Surjective (mk (K := K)) := fun a => ⟨term a, mk_term a⟩

theorem mk_eq (p q : PolyExpr ℕ K) : mk p = mk q ↔ same p q = true :=
  norm_eq (r := same) (hr := same_equiv K) p q

theorem mk_congr {p q : PolyExpr ℕ K}
    (h : ∀ x : ℕ → AlgebraicClosure K, aeval x p.toMv = aeval x q.toMv) :
    mk p = mk q := by
  obtain ⟨x,_,hx⟩ := comparisons K
  obtain ⟨n,hn⟩ := (hx p q).exists
  exact (mk_eq p q).mpr (hn.mpr (h _))

theorem mk_binary (op : PolyExpr ℕ K → PolyExpr ℕ K → PolyExpr ℕ K)
    (h : ∀ (x : ℕ → AlgebraicClosure K) (p q r s : PolyExpr ℕ K),
      aeval x p.toMv = aeval x r.toMv → aeval x q.toMv = aeval x s.toMv →
      aeval x (op p q).toMv = aeval x (op r s).toMv)
    {p q r s : PolyExpr ℕ K} (hp : mk p = mk r) (hq : mk q = mk s) :
    mk (op p q) = mk (op r s) := by
  obtain ⟨x,_,hx⟩ := comparisons K
  obtain ⟨n,h₁,h₂,h₃⟩ := ((hx p r).and ((hx q s).and (hx (op p q) (op r s)))).exists
  exact (mk_eq _ _).mpr (h₃.mpr (h _ _ _ _ _ (h₁.mp ((mk_eq _ _).mp hp))
    (h₂.mp ((mk_eq _ _).mp hq))))

theorem mk_equation (n : ℕ) :
    mk (equation K n) = mk (.const (0 : K)) := by
  obtain ⟨x, hx, hs⟩ := comparisons K
  obtain ⟨m,hm⟩ := (hs (equation K n) (.const 0)).exists
  apply (mk_eq _ _).mpr
  apply hm.mpr
  simpa [PolyExpr.toMv] using hx m n

end Q476.Algo.Closure
