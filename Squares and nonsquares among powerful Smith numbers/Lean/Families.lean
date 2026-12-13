import Factor
import Power

namespace Smith

def SmithNumber (n : ℕ) : Prop := 1 < n ∧ ¬ n.Prime ∧ F n = S n

theorem families (h : ∀ D : ℕ, D = 1 ∨ D = 27 → ∀ M : ℕ, ∃ x : ℕ, M < x ∧ F (D*x^2) = S (D*x^2)) :
    Set.Infinite {n : ℕ | SmithNumber n ∧ Powerful n ∧ IsSquare n} ∧
    Set.Infinite {n : ℕ | SmithNumber n ∧ Powerful n ∧ ¬ IsSquare n} := by
  constructor
  · intro fin
    obtain ⟨M, hM⟩ := fin.bddAbove
    obtain ⟨x, hx, eq⟩ := h 1 (Or.inl rfl) (M+1)
    rw [one_mul] at eq
    have hxx : x < x^2 := by nlinarith
    have hmem : SmithNumber (x^2) ∧ Powerful (x^2) ∧ IsSquare (x^2) :=
      ⟨⟨by omega, (both_composite x (by omega)).1, eq⟩, square_powerful x, x, sq x⟩
    exact (not_le.mpr (show M < x^2 by omega)) (hM (a := x^2) hmem)
  · intro fin
    obtain ⟨M, hM⟩ := fin.bddAbove
    obtain ⟨x, hx, eq⟩ := h 27 (Or.inr rfl) (M+1)
    have hxx : x < x^2 := by nlinarith
    have hmem : SmithNumber (27*x^2) ∧ Powerful (27*x^2) ∧ ¬ IsSquare (27*x^2) :=
      ⟨⟨by omega, (both_composite x (by omega)).2, eq⟩, other_powerful x (by omega)⟩
    exact (not_le.mpr (show M < 27*x^2 by omega)) (hM (a := 27*x^2) hmem)

theorem multipliers : ∃ t : Fin 14 → ℕ, (∀ i, (t i).Prime) ∧ (∀ i, 5 < t i) ∧ Function.Injective t := by
  refine ⟨![7,11,13,17,19,23,29,31,37,41,43,47,53,59], ?_, ?_, ?_⟩
  · decide
  · decide
  · unfold Function.Injective
    decide

end Smith

