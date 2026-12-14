import Q472Search.Config
import Q472Search.Normalize
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic

/-! The standard number-field conclusion, including the Mathlib normalization. -/

namespace Q472Search
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta

variable {K : Type} [Field K] [NumberField K]

theorem totalHeight_le (xs : List K) (d : ℕ) (hd : Module.finrank ℚ K ≤ d)
    (hs : xs.sum = -1)
    (hn : ∀ ys : List K, ys.Sublist xs → ys ≠ [] → ys.sum ≠ 0) :
    totalHeight xs ≤ (bound (xs.length, d) : ℝ) *
      (1 + normalizedLogDiscriminant K + totalHit xs) := by
  let c : Context := { F := K, xs := xs }
  apply le_of_not_gt
  intro h
  exact bound_sound c (xs.length, d) ⟨rfl, hd, hs, hn, h⟩

theorem height_le_totalHeight (xs : List K) :
    0 ≤ totalHeight xs ∧ ∀ x ∈ xs, Arith.height x ≤ totalHeight xs := by
  induction xs with
  | nil => simp [totalHeight]
  | cons a xs ih =>
    rw [show totalHeight (a :: xs) = Arith.height a + totalHeight xs from List.sum_cons]
    refine ⟨add_nonneg (Arith.height_nonneg _) ih.1, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact le_add_of_nonneg_right ih.1
    · exact (ih.2 x h).trans (le_add_of_nonneg_left (Arith.height_nonneg _))

theorem logHeight_le (xs : List K) (d : ℕ) (hd : Module.finrank ℚ K ≤ d)
    (hs : xs.sum = -1)
    (hn : ∀ ys : List K, ys.Sublist xs → ys ≠ [] → ys.sum ≠ 0)
    (x : K) (hx : x ∈ xs) :
    Height.logHeight₁ x / (Module.finrank ℚ K : ℝ) ≤ (bound (xs.length, d) : ℝ) *
      (1 + normalizedLogDiscriminant K + totalHit xs) := by
  rw [← Arith.height_eq]
  exact ((height_le_totalHeight xs).2 x hx).trans (totalHeight_le xs d hd hs hn)

/-- The bound for any selected term divided by the distinguished term. -/
theorem logHeight_div_le (a : K) (ha : a ≠ 0) (xs : List K)
    (d : ℕ) (hd : Module.finrank ℚ K ≤ d)
    (hs : a + xs.sum = 0)
    (hn : ∀ ys : List K, ys.Sublist xs → ys ≠ [] → ys.sum ≠ 0)
    (x : K) (hx : x ∈ xs) :
    Height.logHeight₁ (x / a) / (Module.finrank ℚ K : ℝ) ≤
      (bound (xs.length, d) : ℝ) *
        (1 + normalizedLogDiscriminant K + totalHit (xs.map fun y => y / a)) := by
  obtain ⟨hs', hn'⟩ := normalized_zero_sum a ha xs hs hn
  simpa only [List.length_map] using logHeight_le (xs.map fun y => y / a) d hd hs' hn'
    (x / a) (List.mem_map.mpr ⟨x, hx, rfl⟩)

end Q472Search
