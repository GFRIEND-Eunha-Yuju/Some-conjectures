import Mathlib

namespace Q473.DepthBridge

/-- Finite lists of orders up to ring isomorphism in each dimension give
a single finite list when the dimensions are bounded. -/
theorem finite_orders_bounded_dim {ι : Type*} (T : ι → Type) [∀ i, Ring (T i)]
    (dim : ι → ℕ) (a : ℕ) (hle : ∀ i, dim i ≤ a)
    (hfinite : ∀ r : ℕ, r ≤ a → ∃ s : Set {i : ι // dim i = r}, s.Finite ∧
      ∀ i : {i : ι // dim i = r}, ∃ j ∈ s, Nonempty (T i.val ≃+* T j.val)) :
    ∃ s : Set ι, s.Finite ∧ ∀ i, ∃ j ∈ s, Nonempty (T i ≃+* T j) := by
  choose s hs hrep using fun r : Fin (a + 1) => hfinite r.val (Nat.le_of_lt_succ r.isLt)
  refine ⟨⋃ r : Fin (a + 1), Subtype.val '' s r,
    Set.finite_iUnion (fun r => (hs r).image Subtype.val), ?_⟩
  intro i
  let r : Fin (a + 1) := ⟨dim i, Nat.lt_succ_of_le (hle i)⟩
  obtain ⟨j, hj, he⟩ := hrep r ⟨i, rfl⟩
  exact ⟨j.val, Set.mem_iUnion.mpr ⟨r, j, hj, rfl⟩, he⟩

end Q473.DepthBridge
