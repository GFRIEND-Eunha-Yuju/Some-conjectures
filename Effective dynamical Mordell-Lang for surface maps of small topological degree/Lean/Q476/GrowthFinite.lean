import Mathlib

/-! Section 6. Both searches use the existence of a late enough index.
    Neither search needs to compute this index from a finiteness proof. -/

namespace Q476.Growth

private theorem finite_nat_tail {s : Set ℕ} (hs : s.Finite) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n ∉ s := by
  obtain ⟨upper, bound⟩ := hs.bddAbove
  refine ⟨upper.succ, ?_⟩
  intro n late hn
  exact (not_le.mpr (Nat.lt_of_succ_le late)) (bound hn)

/-- On an injective orbit, Northcott finiteness forces the heights to diverge. -/
theorem northcott_tail {X : Type*} {x : ℕ → X} {height : X → ℝ}
    (hinj : Function.Injective x)
    (hfinite : ∀ t : ℝ, {p : X | height p ≤ t}.Finite) :
    ∀ t : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → t < height (x n) := by
  intro t
  have low : {n : ℕ | height (x n) ≤ t}.Finite := (hfinite t).preimage hinj.injOn
  obtain ⟨N, high⟩ := finite_nat_tail low
  exact ⟨N, fun n late => not_le.mp (high n late)⟩

/-- Beyond a common cutoff, no component is visited twice at distance at most q. -/
theorem returns_tail {d : ℕ} {hit : Fin d → ℕ → Prop}
    (hfinite : ∀ c : Fin d, ∀ j : ℕ, 0 < j → {i : ℕ | hit c i ∧ hit c (i+j)}.Finite) :
    ∀ q : ℕ, ∃ N : ℕ, ∀ c : Fin d, ∀ i j : ℕ, N ≤ i → i < j → j ≤ i+q →
      hit c i → ¬ hit c j := by
  intro q
  have gaps : (Set.Ioc 0 q).Finite := Set.finite_Ioc 0 q
  have starts : (⋃ c : Fin d, ⋃ k ∈ Set.Ioc 0 q,
      {i : ℕ | hit c i ∧ hit c (i+k)}).Finite := by
    apply Set.finite_iUnion
    intro c
    apply gaps.biUnion
    exact fun k hk => hfinite c k hk.1
  obtain ⟨N, absent⟩ := finite_nat_tail starts
  refine ⟨N, ?_⟩
  intro c i j late hij hj first second
  have gap : j - i ∈ Set.Ioc 0 q :=
    ⟨Nat.sub_pos_of_lt hij, Nat.sub_le_iff_le_add'.mpr hj⟩
  apply absent i late
  apply Set.mem_iUnion_of_mem c
  apply Set.mem_biUnion gap
  refine ⟨first, ?_⟩
  rw [Nat.add_sub_of_le hij.le]
  exact second

end Q476.Growth
