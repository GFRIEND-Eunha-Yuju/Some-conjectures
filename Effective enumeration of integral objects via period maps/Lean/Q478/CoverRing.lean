import Mathlib

namespace Q478.Cover

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

private theorem coeff_mul (R : Subalgebra ℤ K) (A B : (Matrix n n K)ˣ)
    (ha : ∀ i j, (A : Matrix n n K) i j ∈ R)
    (hb : ∀ i j, (B : Matrix n n K) i j ∈ R) :
    ∀ i j, ((A * B : (Matrix n n K)ˣ) : Matrix n n K) i j ∈ R := by
  intro i j
  change ((A : Matrix n n K) * (B : Matrix n n K)) i j ∈ R
  rw [Matrix.mul_apply]
  exact R.sum_mem fun k _ => R.mul_mem (ha i k) (hb k j)

/-- Tracking the inverse at the same time makes the entry condition
    stable under word reversal over a ring. -/
def coefficientSubgroup (R : Subalgebra ℤ K) : Subgroup (Matrix n n K)ˣ where
  carrier := {A | (∀ i j, (A : Matrix n n K) i j ∈ R) ∧
    (∀ i j, (↑(A⁻¹) : Matrix n n K) i j ∈ R)}
  one_mem' := by
    have h : ∀ i j : n, (1 : Matrix n n K) i j ∈ R := by
      intro i j
      rw [Matrix.one_apply]
      split
      · exact R.one_mem
      · exact R.zero_mem
    exact ⟨h, by rw [inv_one]; exact h⟩
  mul_mem' := by
    intro A B ha hb
    refine ⟨coeff_mul R A B ha.1 hb.1, ?_⟩
    rw [mul_inv_rev]
    exact coeff_mul R B⁻¹ A⁻¹ hb.2 ha.2
  inv_mem' := by
    intro A ha
    refine ⟨ha.2, ?_⟩
    rw [inv_inv]
    exact ha.1

theorem finite_coefficient_ring (S : Set (Matrix n n K)ˣ) (hS : S.Finite)
    (extra : Set K) (he : extra.Finite) :
    ∃ R : Subalgebra ℤ K, R.FG ∧ extra ⊆ (R : Set K) ∧
      ∀ A ∈ Subgroup.closure S, ∀ i j, (A : Matrix n n K) i j ∈ R := by
  classical
  let : Fintype S := hS.fintype
  let entries := fun p : S × n × n => (p.1.val : Matrix n n K) p.2.1 p.2.2
  let inverses := fun p : S × n × n => (↑(p.1.val⁻¹) : Matrix n n K) p.2.1 p.2.2
  let T := extra ∪ (Set.range entries ∪ Set.range inverses)
  have ht : T.Finite := he.union ((Set.finite_range entries).union (Set.finite_range inverses))
  let R := Algebra.adjoin ℤ T
  have inside : T ⊆ (R : Set K) := Algebra.subset_adjoin
  refine ⟨R, ⟨ht.toFinset, ?_⟩, fun x hx => inside (Or.inl hx), ?_⟩
  · rw [ht.coe_toFinset]
  · have le : Subgroup.closure S ≤ coefficientSubgroup R := by
      apply (Subgroup.closure_le (coefficientSubgroup R)).mpr
      intro A ha
      constructor
      · intro i j
        exact inside (Or.inr (Or.inl ⟨(⟨A, ha⟩, i, j), rfl⟩))
      · intro i j
        exact inside (Or.inr (Or.inr ⟨(⟨A, ha⟩, i, j), rfl⟩))
    exact fun _ h => (le h).1

end Q478.Cover
