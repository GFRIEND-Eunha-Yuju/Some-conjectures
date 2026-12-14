import Q472.Height.NumberField

/-!
# Uniform height gap for ratios of roots on one side

In §4 the two roots in a block can vary. A single positive slope suffices
for every distinct pair. The extra value 1 covers the cases of zero or one
active root. Computing rational height enclosures is a separate input.
-/

namespace Q472.Arithmetic.Gap

open Q472.Height.NumberField

variable {K I : Type*} [Field K] [NumberField K] [Fintype I]

private noncomputable def candidates (x : I → Kˣ) : Finset ℝ := by
  classical
  exact insert 1 (((Finset.univ : Finset (I × I)).filter (fun p => p.1 ≠ p.2)).image
    (fun p => height (x p.1 / x p.2)))

private theorem candidates_nonempty (x : I → Kˣ) : (candidates x).Nonempty := by
  classical
  unfold candidates
  exact ⟨1, Finset.mem_insert_self _ _⟩

/-- A common lower bound for the heights of all off-diagonal ratios. -/
noncomputable def gap (x : I → Kˣ) : ℝ :=
  (candidates x).min' (candidates_nonempty x)

theorem gap_pos (x : I → Kˣ)
    (hx : ∀ i j, i ≠ j → ¬ IsOfFinOrder (x i / x j)) : 0 < gap x := by
  classical
  have h : gap x ∈ candidates x := Finset.min'_mem _ (candidates_nonempty x)
  unfold candidates at h
  rcases Finset.mem_insert.mp h with h1 | hpair
  · rw [h1]
    exact zero_lt_one
  obtain ⟨⟨i, j⟩, hij, heq⟩ := Finset.mem_image.mp hpair
  rw [← heq]
  exact height_pos_of_not_isOfFinOrder _ (hx i j (Finset.mem_filter.mp hij).2)

theorem gap_le (x : I → Kˣ) {i j : I} (hne : i ≠ j) :
    gap x ≤ height (x i / x j) := by
  classical
  have h : height (x i / x j) ∈ candidates x := by
    unfold candidates
    refine Finset.mem_insert.mpr (Or.inr ?_)
    exact Finset.mem_image.mpr
      ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩
  exact Finset.min'_le _ _ h

/-- One rational minorant applies to every pair and every exponent. -/
theorem positive_rational_gap (x : I → Kˣ)
    (hx : ∀ i j, i ≠ j → ¬ IsOfFinOrder (x i / x j)) :
    ∃ δ : ℚ, 0 < δ ∧ (δ : ℝ) < gap x ∧
      ∀ i j, i ≠ j → ∀ n : ℕ, (n : ℝ) * (δ : ℝ) ≤ height ((x i / x j) ^ n) := by
  obtain ⟨δ, hδ, hlt⟩ := exists_rat_btwn (gap_pos x hx)
  refine ⟨δ, by exact_mod_cast hδ, hlt, ?_⟩
  intro i j hij n
  rw [height_pow]
  exact mul_le_mul_of_nonneg_left (hlt.le.trans (gap_le x hij)) (Nat.cast_nonneg _)

/-- A lower bound at most one also covers a side with no distinct pair. -/
theorem le_gap (x : I → Kˣ) {δ : ℝ} (hδ : δ ≤ 1)
    (hx : ∀ i j, i ≠ j → δ ≤ height (x i / x j)) : δ ≤ gap x := by
  classical
  have h : gap x ∈ candidates x := Finset.min'_mem _ (candidates_nonempty x)
  unfold candidates at h
  rcases Finset.mem_insert.mp h with h1 | hpair
  · rw [h1]
    exact hδ
  obtain ⟨⟨i, j⟩, hij, heq⟩ := Finset.mem_image.mp hpair
  rw [← heq]
  exact hx i j (Finset.mem_filter.mp hij).2

end Q472.Arithmetic.Gap
