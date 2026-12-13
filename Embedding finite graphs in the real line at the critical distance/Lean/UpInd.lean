import Mathlib

namespace Q400

/-- An independent set in the circular clique has size at most q. -/
theorem independent {p q : ℕ} (hp : 2*q < p) (hq : 0 < q) (s : Finset (Fin p))
    (hs : ∀ i ∈ s, ∀ j ∈ s, ¬ ((q : ℤ) ≤ |(i.val : ℤ) - j.val| ∧
      |(i.val : ℤ) - j.val| ≤ (p : ℤ) - q)) : s.card ≤ q := by
  by_cases h : s.Nonempty
  · let a := s.min' h
    have ha : a ∈ s := s.min'_mem h
    let f : Fin p → ℕ := fun i =>
      if i.val - a.val < q then i.val - a.val else i.val - a.val - (p-q)
    have sep : ∀ i ∈ s, ∀ j ∈ s, j.val ≤ i.val →
        i.val - j.val < q ∨ p-q < i.val - j.val := by
      intro i hi j hj hji
      have H := hs i hi j hj
      rw [abs_of_nonneg (show 0 ≤ (i.val : ℤ) - j.val by omega)] at H
      omega
    have least : ∀ i ∈ s, a.val ≤ i.val := fun i hi => s.min'_le i hi
    calc
      s.card ≤ (Finset.range q).card := by
        apply Finset.card_le_card_of_injOn f
        · intro i hi
          have h₁ := sep i hi a ha (least i hi)
          rw [Finset.mem_coe, Finset.mem_range]
          unfold f
          split <;> omega
        · intro i hi j hj he
          have h₁ := least i hi
          have h₂ := least j hj
          have h₃ := sep i hi a ha h₁
          have h₄ := sep j hj a ha h₂
          have h₅ := sep i hi j hj
          have h₆ := sep j hj i hi
          apply Fin.ext
          unfold f at he
          split_ifs at he <;> omega
      _ = q := Finset.card_range q
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
    exact Nat.zero_le _

end Q400
