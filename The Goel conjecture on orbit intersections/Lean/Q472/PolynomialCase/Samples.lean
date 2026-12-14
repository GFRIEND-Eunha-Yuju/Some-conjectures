import Mathlib

/-!
The polynomial branch tests an evaluator on the rational integers from
zero through the degree bound. Only the proof needs a polynomial witness.
-/

namespace Q472.PolynomialCase.Samples

def zero (D : ℕ) (f : ℚ → ℚ) : Bool :=
  decide (∀ i : Fin (D + 1), f (i.val : ℚ) = 0)

theorem eq_zero_by_samples (D : ℕ) (p : Polynomial ℚ) (hd : p.natDegree ≤ D)
    (h : ∀ i : Fin (D + 1), p.eval (i.val : ℚ) = 0) : p = 0 := by
  refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (f := fun i : Fin (D + 1) => (i.val : ℚ)) ?_ h ?_
  · intro i j hij
    exact Fin.ext (Nat.cast_injective hij)
  · rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le hd

theorem zero_iff (D : ℕ) (f : ℚ → ℚ) (p : Polynomial ℚ)
    (hd : p.natDegree ≤ D) (he : ∀ t, p.eval t = f t) :
    zero D f = true ↔ ∀ t, f t = 0 := by
  unfold zero
  rw [decide_eq_true_eq]
  constructor
  · intro h t
    have hp : p = 0 := eq_zero_by_samples D p hd (fun i => (he _).trans (h i))
    rw [← he, hp, Polynomial.eval_zero]
  · intro h i
    exact h _

theorem eq_by_samples (D : ℕ) (p q : Polynomial ℚ)
    (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ D)
    (h : ∀ i : Fin (D + 1), p.eval (i.val : ℚ) = q.eval (i.val : ℚ)) :
    p = q := by
  apply sub_eq_zero.mp
  refine eq_zero_by_samples D (p - q) ?_ ?_
  · refine le_trans (b := max p.natDegree q.natDegree) ?_ (max_le hp hq)
    apply Polynomial.natDegree_sub_le
  · intro i
    rw [Polynomial.eval_sub, h i, sub_self]

end Q472.PolynomialCase.Samples
