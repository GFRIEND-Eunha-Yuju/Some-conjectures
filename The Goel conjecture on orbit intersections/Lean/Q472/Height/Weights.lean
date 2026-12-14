import Mathlib

/-!
# Finite-place estimates for the truncated radical

Sections 2 and 3 of Q472. A place contributes its weight at most once,
including at ramified primes. The inputs from number-field arithmetic are
the support cover, the two local height bounds, and the residue-degree law.
-/

namespace Q472.Height.Weights

variable {ι P Q : Type*}

/-- The fixed bad places and the varying coefficient supports may overlap. -/
theorem radical_le (indexes : Finset ι) (bad radical : Finset P)
    (support : ι → Finset P) (w : P → ℝ) (hw : ∀ p, 0 ≤ w p)
    (cover : ∀ p ∈ radical, p ∈ bad ∨ ∃ i ∈ indexes, p ∈ support i) :
    (∑ p ∈ radical, w p) ≤ (∑ p ∈ bad, w p) +
      ∑ i ∈ indexes, ∑ p ∈ support i, w p := by
  classical
  induction indexes using Finset.induction_on generalizing bad with
  | empty =>
    simp only [Finset.sum_empty, add_zero]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simpa using cover p hp
    · exact fun p _ _ => hw p
  | @insert i indexes hi ih =>
    have nextCover : ∀ p ∈ radical,
        p ∈ bad ∪ support i ∨ ∃ j ∈ indexes, p ∈ support j := by
      intro p hp
      rcases cover p hp with hb | ⟨j, hj, hs⟩
      · exact Or.inl (Finset.mem_union.mpr (Or.inl hb))
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact Or.inl (Finset.mem_union.mpr (Or.inr hs))
      · exact Or.inr ⟨j, hj, hs⟩
    rw [Finset.sum_insert hi, ← add_assoc]
    refine (ih (bad ∪ support i) nextCover).trans (add_le_add ?_ le_rfl)
    rw [← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => hw p)

/-- For a nonunit the absolute local logarithm is at least one place weight.
The two input sums are bounded by the heights of the value and its inverse. -/
theorem coefficient_support_le (support : Finset P) (w localLog : P → ℝ)
    (height : ℝ)
    (nonunit : ∀ p ∈ support, w p ≤ localLog p ∨ w p ≤ -localLog p)
    (positive : (∑ p ∈ support, max (localLog p) 0) ≤ height)
    (negative : (∑ p ∈ support, max (-localLog p) 0) ≤ height) :
    (∑ p ∈ support, w p) ≤ 2 * height := by
  rw [two_mul]
  refine le_trans ?_ (add_le_add positive negative)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  rcases nonunit p hp with h | h
  · exact (h.trans (le_max_left _ _)).trans (le_add_of_nonneg_right (le_max_right _ _))
  · exact (h.trans (le_max_left _ _)).trans (le_add_of_nonneg_left (le_max_right _ _))

/-- Outside the bad set the exponential factors are units. If all the
coefficient orders vanish there, then all the term orders agree. -/
theorem block_radical_le (indexes : Finset ι) (bad radical : Finset P)
    (support : ι → Finset P) (w : P → ℝ) (hw : ∀ p, 0 ≤ w p)
    (order : ι → P → ℤ) (height : ι → ℝ)
    (different : ∀ p ∈ radical, ∃ i ∈ indexes, ∃ j ∈ indexes, order i p ≠ order j p)
    (unit : ∀ i ∈ indexes, ∀ p ∉ bad, p ∉ support i → order i p = 0)
    (coeff : ∀ i ∈ indexes, (∑ p ∈ support i, w p) ≤ 2 * height i) :
    (∑ p ∈ radical, w p) ≤ (∑ p ∈ bad, w p) + 2 * ∑ i ∈ indexes, height i := by
  classical
  have cover : ∀ p ∈ radical, p ∈ bad ∨ ∃ i ∈ indexes, p ∈ support i := by
    intro p hp
    by_cases hb : p ∈ bad
    · exact Or.inl hb
    obtain ⟨i, hi, j, hj, hne⟩ := different p hp
    by_cases hs : p ∈ support i
    · exact Or.inr ⟨i, hi, hs⟩
    refine Or.inr ⟨j, hj, ?_⟩
    by_contra ht
    exact hne ((unit i hi p hb hs).trans (unit j hj p hb ht).symm)
  rw [Finset.mul_sum]
  exact (radical_le indexes bad radical support w hw cover).trans
    (add_le_add le_rfl (Finset.sum_le_sum coeff))

/-- Restricting to the places above the old radical suffices. Here the
weights are unnormalized log norms. The sum of residue degrees in any fiber
is bounded by the relative degree, which cancels in the normalized bound. -/
theorem normalized_radical_le (downstairs : Finset P) (upstairs : Finset Q)
    (fiber : P → Finset Q) (w : P → ℝ) (v residueDegree : Q → ℝ)
    (baseDegree relativeDegree : ℝ)
    (hb : 0 < baseDegree) (hr : 0 < relativeDegree)
    (hw : ∀ p, 0 ≤ w p) (hv : ∀ q, 0 ≤ v q)
    (cover : ∀ q ∈ upstairs, ∃ p ∈ downstairs, q ∈ fiber p)
    (norm : ∀ p ∈ downstairs, ∀ q ∈ fiber p, v q = residueDegree q * w p)
    (degree : ∀ p ∈ downstairs, (∑ q ∈ fiber p, residueDegree q) ≤ relativeDegree) :
    (∑ q ∈ upstairs, v q) / (relativeDegree * baseDegree) ≤
      (∑ p ∈ downstairs, w p) / baseDegree := by
  have total : (∑ q ∈ upstairs, v q) ≤ ∑ p ∈ downstairs, ∑ q ∈ fiber p, v q := by
    simpa only [Finset.sum_empty, zero_add] using
      radical_le downstairs ∅ upstairs fiber v hv (fun q hq => Or.inr (cover q hq))
  calc
    _ ≤ (relativeDegree * ∑ p ∈ downstairs, w p) /
        (relativeDegree * baseDegree) := by
      refine div_le_div_of_nonneg_right ?_ (mul_pos hr hb).le
      refine total.trans ?_
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p hp
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (degree p hp) (hw p))
      rw [Finset.sum_mul]
      exact le_of_eq (Finset.sum_congr rfl (norm p hp))
    _ = _ := mul_div_mul_left _ _ hr.ne'

end Q472.Height.Weights
