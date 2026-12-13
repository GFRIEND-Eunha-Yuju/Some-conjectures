import Factor

namespace Smith

private theorem factorial_weight (e : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), (n.primeFactorsList.map e).sum) =
      (N.factorial.primeFactorsList.map e).sum := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
      ((Nat.perm_primeFactorsList_mul (Nat.succ_ne_zero N)
        (Nat.factorial_ne_zero N)).map e).sum_eq,
      List.map_append, List.sum_append, add_comm]

private theorem list_weight (e : ℕ → ℝ) (t : Finset ℕ) (l : List ℕ)
    (hl : ∀ p ∈ l, p ∈ t) :
    (l.map e).sum = ∑ p ∈ t, (l.count p : ℝ) * e p := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hl a (by simp)
    rw [List.map_cons, List.sum_cons, ih (fun p hp => hl p (by simp [hp])), add_comm]
    simp only [List.count_cons, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single_of_mem a ha]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]

private theorem factorial_weight_bound (N p : ℕ) (hp : p.Prime) :
    (N.factorial.factorization p : ℝ) * (p : ℝ) ≤ 2 * (N : ℝ) := by
  have hmul := Nat.mul_le_mul_right (p-1) (Nat.factorization_factorial_le_div_pred hp N)
  have h := hmul.trans (Nat.div_mul_le_self N (p-1))
  have h' : N.factorial.factorization p * p ≤ 2 * N := by
    calc
      _ ≤ N.factorial.factorization p * (2 * (p-1)) :=
        Nat.mul_le_mul_left _ (by have := hp.two_le; omega)
      _ = 2 * (N.factorial.factorization p * (p-1)) := by ring
      _ ≤ 2 * N := Nat.mul_le_mul_left _ h
  exact_mod_cast h'

/-- Summing the weights of prime factors with multiplicity over a whole interval
reduces to the valuations of a factorial. -/
theorem aggregate (e : ℕ → ℝ) (he : ∀ p, 0 ≤ e p) (N : ℕ) :
    (∑ n ∈ Finset.range N, (n.primeFactorsList.map e).sum) ≤
      2 * (N : ℝ) * (∑ p ∈ Finset.Icc 2 N, e p / (p : ℝ)) := by
  calc
    _ ≤ ∑ n ∈ Finset.range (N + 1), (n.primeFactorsList.map e).sum := by
      rw [Finset.sum_range_succ]
      apply le_add_of_nonneg_right
      apply List.sum_nonneg
      intro x hx
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
      exact he p
    _ = ∑ p ∈ N.factorial.primeFactorsList.toFinset,
        (N.factorial.factorization p : ℝ) * e p := by
      rw [factorial_weight, list_weight e N.factorial.primeFactorsList.toFinset _
        (fun _ hp => List.mem_toFinset.mpr hp)]
      simp only [Nat.primeFactorsList_count_eq]
    _ ≤ ∑ p ∈ N.factorial.primeFactorsList.toFinset,
        2 * (N : ℝ) * (e p / (p : ℝ)) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have prime := Nat.prime_of_mem_primeFactorsList (List.mem_toFinset.mp hp)
      rw [← mul_div_assoc, le_div_iff₀ (by exact_mod_cast prime.pos : 0 < (p : ℝ)),
        mul_right_comm]
      exact mul_le_mul_of_nonneg_right (factorial_weight_bound N p prime) (he p)
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro p hp
        have hm := List.mem_toFinset.mp hp
        have prime := Nat.prime_of_mem_primeFactorsList hm
        exact Finset.mem_Icc.mpr ⟨prime.two_le,
          prime.dvd_factorial.mp (Nat.dvd_of_mem_primeFactorsList hm)⟩
      · intro p _ _
        have := he p
        positivity

end Smith
