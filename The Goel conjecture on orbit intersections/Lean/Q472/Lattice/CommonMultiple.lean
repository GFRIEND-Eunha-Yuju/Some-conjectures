import Mathlib

/-!
For the finite set supplied by Northcott's theorem, clear the denominators
of all points having a positive multiple in the generated subgroup.
The proof only uses finiteness and the additive group operations.
-/

namespace Q472.Lattice.CommonMultiple

variable {G : Type*} [AddCommGroup G] {r : ℕ}

theorem uniform (g : (Fin r → ℤ) →+ G) (s : Set G) (hs : s.Finite) :
    ∃ e : ℕ, 0 < e ∧ ∀ x ∈ s, (∃ n : ℕ, 0 < n ∧ ∃ z, n • x = g z) →
      ∃ y, e • x = g y := by
  classical
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    refine ⟨1, Nat.zero_lt_one, ?_⟩
    simp
  | @insert a s _ _ ih =>
    obtain ⟨e, he, hold⟩ := ih
    by_cases ha : ∃ n : ℕ, 0 < n ∧ ∃ z, n • a = g z
    · obtain ⟨n, hn, z, hz⟩ := ha
      refine ⟨e * n, Nat.mul_pos he hn, ?_⟩
      intro x hx feasible
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact ⟨e • z, by rw [mul_smul, hz, map_nsmul]⟩
      · obtain ⟨y, hy⟩ := hold x hx feasible
        exact ⟨n • y, by rw [Nat.mul_comm e n, mul_smul, hy, map_nsmul]⟩
    · refine ⟨e, he, ?_⟩
      intro x hx feasible
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact (ha feasible).elim
      · exact hold x hx feasible

end Q472.Lattice.CommonMultiple
