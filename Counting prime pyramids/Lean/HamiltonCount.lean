import Mathlib

namespace Q404
open scoped Classical

/-- A transversal of long permutation cycles has at most d elements. -/
theorem fewCycles {α : Type} [Fintype α] (σ : Equiv.Perm α) (d : ℕ)
    (hn : 0 < Fintype.card α)
    (h : ∀ i, (Fintype.card α : ℝ) ≤ d *
      ((Finset.univ.filter fun j => σ.SameCycle i j).card : ℝ))
    (T : Finset α) (hT : ∀ i ∈ T, ∀ j ∈ T, σ.SameCycle i j → i = j) :
    T.card ≤ d := by
  let C (i : α) := Finset.univ.filter fun j => σ.SameCycle i j
  have hd : (T : Set α).PairwiseDisjoint C := by
    intro i hi j hj hij
    refine Finset.disjoint_left.mpr ?_
    intro k hik hjk
    exact hij (hT i hi j hj ((Finset.mem_filter.mp hik).2.trans
      (Finset.mem_filter.mp hjk).2.symm))
  have hb : ∑ i ∈ T, (C i).card ≤ Fintype.card α := by
    rw [← Finset.card_biUnion hd]
    exact Finset.card_le_univ _
  apply Nat.le_of_mul_le_mul_right _ hn
  calc
    T.card * Fintype.card α = ∑ _i ∈ T, Fintype.card α := by simp
    _ ≤ ∑ i ∈ T, d * (C i).card := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : (Fintype.card α : ℝ) ≤ (d : ℝ) * ((C i).card : ℝ) := h i
      exact_mod_cast hi
    _ = d * ∑ i ∈ T, (C i).card := (Finset.mul_sum ..).symm
    _ ≤ d * Fintype.card α := Nat.mul_le_mul_left _ hb

end Q404
#print axioms Q404.fewCycles
