import Q472.Univariate.Regroup

/-! Compute the grouped supports used in Univariate.Search from base values,
an evaluator for each weight, and a common degree bound. The polynomials
are used only to certify the evaluator and the bound. -/

namespace Q472.Univariate.Samples

variable {ι K : Type*} [Field K] [DecidableEq K]

def compute (s : Finset ι) (a : ι → Kˣ) (w : ι → ℕ → K) (b d D : ℕ) : Finset Kˣ :=
  (s.image (fun i => a i ^ d)).filter fun u =>
    ∃ k : Fin (D + 1),
      (∑ i ∈ s with a i ^ d = u, w i (b + d * k.val) * (a i : K) ^ b) ≠ 0

theorem degree_le (s : Finset ι) (a : ι → Kˣ) (p : ι → Polynomial K)
    (b d D : ℕ) (hdeg : ∀ i ∈ s, (p i).natDegree ≤ D) (u : Kˣ) :
    (Regroup.coeff s a p b d u).natDegree ≤ D := by
  have hlin : (Polynomial.C (b : K) + Polynomial.C (d : K) * Polynomial.X).natDegree ≤ 1 := by
    refine le_trans (b := max (Polynomial.C (b : K)).natDegree
      (Polynomial.C (d : K) * Polynomial.X).natDegree) ?_ (max_le ?_ ?_)
    · apply Polynomial.natDegree_add_le
    · simp
    · refine Polynomial.natDegree_mul_le.trans ?_
      simp
  unfold Regroup.coeff
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
  intro i hi
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, add_zero, Polynomial.natDegree_comp]
  exact (Nat.mul_le_mul (hdeg i (Finset.mem_filter.mp hi).1) hlin).trans (Nat.mul_one D).le

theorem compute_eq_active [CharZero K] (s : Finset ι) (a : ι → Kˣ)
    (w : ι → ℕ → K) (p : ι → Polynomial K) (b d D : ℕ)
    (hw : ∀ i n, w i n = (p i).eval (n : K))
    (hdeg : ∀ i ∈ s, (p i).natDegree ≤ D) :
    compute s a w b d D = Regroup.active s a p b d := by
  unfold compute Regroup.active
  apply Finset.filter_congr
  intro u _
  have heval (k : Fin (D + 1)) :
      (∑ i ∈ s with a i ^ d = u, w i (b + d * k.val) * (a i : K) ^ b) =
        (Regroup.coeff s a p b d u).eval (k.val : K) := by
    simp only [hw, Regroup.coeff, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      Nat.cast_add, Nat.cast_mul]
  constructor
  · rintro ⟨k, hk⟩ hz
    apply hk
    rw [heval, hz, Polynomial.eval_zero]
  · intro hn
    by_contra h
    apply hn
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f := fun k : Fin (D + 1) => (k.val : K)) ?_ ?_ ?_
    · intro i j hij
      exact Fin.ext (Nat.cast_injective hij)
    · intro k
      rw [← heval]
      by_contra hk
      exact h ⟨k, hk⟩
    · rw [Fintype.card_fin]
      exact Nat.lt_succ_of_le (degree_le s a p b d D hdeg u)

end Q472.Univariate.Samples
