import Mathlib

/-!
# Q476. Uniformly clearing coefficients in the visible field

Each fraction is represented at a single filtration index. Multiplying
denominators adds the indices, so a finite family has a common shift.
-/

namespace Q476.GeomClearVisible

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

noncomputable def visible (U : ℕ → Submodule K E) : IntermediateField K E :=
  IntermediateField.adjoin K (⋃ n, (U n : Set E))

theorem mem_visible (U : ℕ → Submodule K E) (n : ℕ) (x : E) (hx : x ∈ U n) :
    x ∈ visible U :=
  IntermediateField.subset_adjoin K _ (Set.mem_iUnion.mpr ⟨n, hx⟩)

variable (U : ℕ → Submodule K E) (hmono : Monotone U) (h1 : (1 : E) ∈ U 0)
  (hmul : ∀ n m, ∀ x ∈ U n, ∀ y ∈ U m, x * y ∈ U (n + m))

include hmono h1 hmul

/-- The numerator and denominator can always be taken in the same piece. -/
theorem clear_one (z : E) (hz : z ∈ visible U) :
    ∃ (u : E) (c : ℕ), u ≠ 0 ∧ u ∈ U c ∧ u * z ∈ U c := by
  unfold visible at hz
  refine IntermediateField.adjoin_induction K
    (motive := fun x _ => ∃ (u : E) (c : ℕ), u ≠ 0 ∧ u ∈ U c ∧ u * x ∈ U c)
    ?_ ?_ ?_ ?_ ?_ hz
  · intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact ⟨1, n, one_ne_zero, hmono (Nat.zero_le n) h1, by simpa using hn⟩
  · intro x
    refine ⟨1, 0, one_ne_zero, h1, ?_⟩
    simpa only [Algebra.smul_def, mul_one, one_mul] using (U 0).smul_mem x h1
  · rintro x y _ _ ⟨u, n, hu, hun, hx⟩ ⟨v, m, hv, hvm, hy⟩
    refine ⟨u*v, n+m, mul_ne_zero hu hv, hmul n m u hun v hvm, ?_⟩
    rw [show u*v*(x+y) = (u*x)*v + u*(v*y) by ring]
    exact (U (n+m)).add_mem (hmul n m _ hx _ hvm) (hmul n m _ hun _ hy)
  · rintro x _ ⟨u, n, hu, hun, hx⟩
    by_cases h : x = 0
    · exact ⟨u, n, hu, hun, by simp [h]⟩
    · refine ⟨u*x, n, mul_ne_zero hu h, hx, ?_⟩
      rw [mul_assoc, mul_inv_cancel₀ h, mul_one]
      exact hun
  · rintro x y _ _ ⟨u, n, hu, hun, hx⟩ ⟨v, m, hv, hvm, hy⟩
    refine ⟨u*v, n+m, mul_ne_zero hu hv, hmul n m u hun v hvm, ?_⟩
    rw [show u*v*(x*y) = (u*x)*(v*y) by ring]
    exact hmul n m _ hx _ hy

theorem clear_finset_with_denominator (s : Finset (visible U)) :
    ∃ (u : E) (c : ℕ), u ≠ 0 ∧ u ∈ U c ∧ ∀ x ∈ s, u * (x : E) ∈ U c := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 0, one_ne_zero, h1, by simp⟩
  | @insert x s _ ih =>
    obtain ⟨u, n, hu, hun, hx⟩ := clear_one U hmono h1 hmul x x.property
    obtain ⟨v, m, hv, hvm, hs⟩ := ih
    refine ⟨u*v, n+m, mul_ne_zero hu hv, hmul n m u hun v hvm, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · rw [mul_right_comm]
      exact hmul n m _ hx _ hvm
    · rw [mul_assoc]
      exact hmul n m _ hun _ (hs y hy)

/-- Form of the clearing condition used for projection rank bounds. -/
theorem clear_finset (s : Finset (visible U)) :
    ∃ (u : E) (c : ℕ), u ≠ 0 ∧ ∀ x ∈ s, u * (x : E) ∈ U c := by
  obtain ⟨u, c, hu, _, hs⟩ := clear_finset_with_denominator U hmono h1 hmul s
  exact ⟨u, c, hu, hs⟩

theorem clear_family {ι : Type*} [Finite ι] (z : ι → visible U) :
    ∃ (u : E) (c : ℕ), u ≠ 0 ∧ u ∈ U c ∧ ∀ i, u * (z i : E) ∈ U c := by
  classical
  letI := Fintype.ofFinite ι
  obtain ⟨u, c, hu, huc, hs⟩ :=
    clear_finset_with_denominator U hmono h1 hmul (Finset.univ.image z)
  exact ⟨u, c, hu, huc, fun i => hs _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)⟩

end Q476.GeomClearVisible
