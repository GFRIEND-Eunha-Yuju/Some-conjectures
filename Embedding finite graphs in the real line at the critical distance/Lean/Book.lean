import Base

namespace EES

def book : SimpleGraph (Fin 5) where
  Adj i j := i ≠ j ∧ (i.val < 2 ∨ j.val < 2)
  symm := by constructor; intro i j h; exact ⟨Ne.symm h.1, h.2.symm⟩
  loopless := by constructor; intro i h; exact h.1 rfl

private theorem two_places {a b : ℝ} (h : 1 ≤ |a - b| ∧ |a - b| ≤ 2) :
    ∃ u v : ℝ, ∀ z : ℝ, (1 ≤ |a - z| ∧ |a - z| ≤ 2) →
      (1 ≤ |b - z| ∧ |b - z| ≤ 2) → z = u ∨ z = v := by
  simp only [abs_eq_max_neg, le_max_iff, max_le_iff] at *
  rcases h.1 with h₁ | h₁
  · by_cases e : a - b = 2
    · exact ⟨b + 1, b + 1, by intros; grind⟩
    · exact ⟨b - 1, b + 2, by intros; grind⟩
  · by_cases e : b - a = 2
    · exact ⟨a + 1, a + 1, by intros; grind⟩
    · exact ⟨a - 1, a + 2, by intros; grind⟩

set_option maxHeartbeats 2000000 in
theorem book_fails : Fails book 2 := by
  constructor
  · intro δ h
    refine ⟨![0, 1, 2, (δ + 2) / 2, δ], ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num <;> linarith
    · intro i j hij
      change i ≠ j ∧ (i.val < 2 ∨ j.val < 2) at hij
      fin_cases i <;> fin_cases j <;>
        norm_num at hij <;> norm_num [abs_eq_max_neg, le_max_iff, max_le_iff] <;> grind
  · rintro ⟨x, h, e⟩
    obtain ⟨u, v, hu⟩ := two_places (e 0 1 (by change (0 : Fin 5) ≠ 1 ∧ _; exact ⟨by decide, Or.inl (by decide)⟩))
    have edge (i j : Fin 5) (hi : i.val < 2) (hj : 2 ≤ j.val) : book.Adj i j :=
      ⟨by omega, Or.inl hi⟩
    have choices (j : Fin 5) (hj : 2 ≤ j.val) :=
      hu (x j) (e 0 j (edge 0 j (by decide) hj)) (e 1 j (edge 1 j (by decide) hj))
    have h23 : x 2 ≠ x 3 := h.ne (by decide)
    have h24 : x 2 ≠ x 4 := h.ne (by decide)
    have h34 : x 3 ≠ x 4 := h.ne (by decide)
    have c2 := choices 2 (by decide)
    have c3 := choices 3 (by decide)
    have c4 := choices 4 (by decide)
    grind

end EES

