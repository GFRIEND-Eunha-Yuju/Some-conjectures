import Mathlib

/-!
# Local terms in the pluricanonical height estimate

The chart may depend on the point. Only the bound must be independent of it.
The compact space may include points at which the rational functions used in
the height calculation cannot be evaluated. We evaluate those functions only
on the indexed family of admissible points.
-/

open Filter
open scoped Topology

namespace Q473.Height

variable {X A I : Type*} [TopologicalSpace X]

/-- A finite subcover bounds the constants of local witnesses uniformly.
The predicate need not be monotone in the bound. -/
theorem compact_chart_bound {s : Set X} (hs : IsCompact s)
    (P : X → A → ℝ → Prop)
    (hlocal : ∀ x ∈ s, ∃ a : A, ∃ c : ℝ, ∀ᶠ y in 𝓝 x, P y a c) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ y ∈ s, ∃ a : A, ∃ c : ℝ, c ≤ C ∧ P y a c := by
  classical
  choose chart bound h using (fun x : s => hlocal x.val x.property)
  obtain ⟨t, ht⟩ := hs.elim_nhds_subcover'
    (fun x hx => {y | P y (chart ⟨x, hx⟩) (bound ⟨x, hx⟩)})
    (fun x hx => h ⟨x, hx⟩)
  obtain ⟨B, hB⟩ := (t.finite_toSet.image bound).bddAbove
  refine ⟨max 1 B, le_max_left _ _, ?_⟩
  intro y hy
  obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (ht hy)
  obtain ⟨hzt, hyz⟩ := Set.mem_iUnion.mp hz
  exact ⟨chart z, bound z, le_trans (hB ⟨z, hzt, rfl⟩) (le_max_right _ _), hyz⟩

/-- The ratio can be given arbitrary values outside its chart. Continuity
at the chosen center and a neighborhood on which the chart works suffice. -/
theorem compact_continuous_chart_bound {s : Set X} (hs : IsCompact s)
    (valid : X → A → Prop) (ratio : X → A → ℝ)
    (hlocal : ∀ x ∈ s, ∃ a : A, (∀ᶠ y in 𝓝 x, valid y a) ∧
      ContinuousAt (fun y => ratio y a) x) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ y ∈ s, ∃ a : A, valid y a ∧ ratio y a ≤ C := by
  have h : ∀ x ∈ s, ∃ a : A, ∃ c : ℝ, ∀ᶠ y in 𝓝 x, valid y a ∧ ratio y a ≤ c := by
    intro x hx
    obtain ⟨a, ha, hc⟩ := hlocal x hx
    refine ⟨a, ratio x a + 1, ?_⟩
    have ht : Tendsto (fun y => ratio y a) (𝓝 x) (𝓝 (ratio x a)) := hc
    have hb : ∀ᶠ y in 𝓝 x, ratio y a < ratio x a + 1 :=
      ht (isOpen_Iio.mem_nhds (show ratio x a ∈ Set.Iio (ratio x a + 1) from
        lt_add_of_pos_right (ratio x a) zero_lt_one))
    filter_upwards [ha, hb] with y hv hy
    exact ⟨hv, hy.le⟩
  obtain ⟨C, hC, hcover⟩ := compact_chart_bound hs
    (fun y a c => valid y a ∧ ratio y a ≤ c) h
  refine ⟨C, hC, ?_⟩
  intro y hy
  obtain ⟨a, c, hc, ha, hr⟩ := hcover y hy
  exact ⟨a, ha, hr.trans hc⟩

/-- Local logarithmic inequality at an exceptional place. -/
theorem log_le_jacobian_with_penalty {G C J penalty penaltyBound : ℝ} {m : ℕ}
    (hG : 0 < G) (hC : 0 < C) (hJ : 0 < J) (hbound : G ≤ C * J ^ m)
    (hp : penalty ≤ penaltyBound) :
    Real.log G ≤ (m : ℝ) * (Real.log J - penalty) +
      (Real.log C + (m : ℝ) * penaltyBound) := by
  calc
    Real.log G ≤ Real.log (C * J ^ m) := Real.log_le_log hG hbound
    _ = Real.log C + (m : ℝ) * Real.log J := by
      rw [Real.log_mul hC.ne' (pow_pos hJ m).ne', Real.log_pow]
    _ = (m : ℝ) * (Real.log J - penalty) +
        (Real.log C + (m : ℝ) * penalty) := by ring
    _ ≤ _ := add_le_add le_rfl
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg m)))

/-- A unit tuple at a good finite place gives zero penalty and no error. -/
theorem log_le_jacobian_good {G J penalty : ℝ} {m : ℕ}
    (hG : 0 < G) (hJ : 0 < J) (hbound : G ≤ J ^ m) (hp : penalty = 0) :
    Real.log G ≤ (m : ℝ) * (Real.log J - penalty) := by
  simpa only [Real.log_one, mul_zero, add_zero] using
    log_le_jacobian_with_penalty (C := 1) (m := m) hG zero_lt_one hJ
      (by simpa only [one_mul] using hbound) hp.le

/-- Apply the continuous chart estimate to an arbitrary sequence of points.
Here `ratio` represents the maximum of the absolute values of the regular
functions in (2), and `G` is the maximum before division by the Jacobian. -/
theorem compact_log_jacobian_bound {s : Set X} (hs : IsCompact s)
    (valid : X → A → Prop) (ratio : X → A → ℝ)
    (hlocal : ∀ x ∈ s, ∃ a : A, (∀ᶠ y in 𝓝 x, valid y a) ∧
      ContinuousAt (fun y => ratio y a) x)
    (point : I → X) (hpoint : ∀ i, point i ∈ s)
    (G : I → ℝ) (J penalty : I → A → ℝ) (m : ℕ) (penaltyBound : ℝ)
    (hG : ∀ i, 0 < G i)
    (hJ : ∀ i a, valid (point i) a → 0 < J i a)
    (hratio : ∀ i a, valid (point i) a → G i = ratio (point i) a * J i a ^ m)
    (hp : ∀ i a, valid (point i) a → penalty i a ≤ penaltyBound) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ chart : I → A, ∀ i, valid (point i) (chart i) ∧
      Real.log (G i) ≤ (m : ℝ) * (Real.log (J i (chart i)) - penalty i (chart i)) +
        (Real.log C + (m : ℝ) * penaltyBound) := by
  obtain ⟨C, hC, hcover⟩ := compact_continuous_chart_bound hs valid ratio hlocal
  choose chart hv hb using (fun i => hcover (point i) (hpoint i))
  refine ⟨C, hC, chart, ?_⟩
  intro i
  have hj := hJ i (chart i) (hv i)
  refine ⟨hv i, log_le_jacobian_with_penalty (hG i) (lt_of_lt_of_le zero_lt_one hC)
    hj ?_ (hp i (chart i) (hv i))⟩
  rw [hratio i (chart i) (hv i)]
  exact mul_le_mul_of_nonneg_right (hb i) (pow_pos hj m).le

end Q473.Height
