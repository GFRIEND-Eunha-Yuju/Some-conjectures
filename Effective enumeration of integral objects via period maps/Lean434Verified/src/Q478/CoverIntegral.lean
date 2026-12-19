import Q478.CoverEntries
import Q478.CoverLift
import Q478.CoverRing

namespace Q478.Cover

variable {G K n : Type*} [Group G] [Field K] [Fintype n] [DecidableEq n]

/-- One coefficient algebra suffices for the whole group and the chosen
nonzero matrix entries of every element to be excluded. -/
theorem integral_representation (M : G →* (Matrix n n K)ˣ)
    (faithful : Function.Injective M)
    (generators : Set (Matrix n n K)ˣ) (fg : generators.Finite)
    (generated : ∀ g, M g ∈ Subgroup.closure generators)
    (S : Set G) (hs : S.Finite) (hne : ∀ g ∈ S, g ≠ 1) :
    ∃ A : Subalgebra ℤ K, A.FG ∧ ∃ L : G →* (Matrix n n A)ˣ,
      (∀ g i j, ((L g).val i j : K) = (M g).val i j) ∧
      (∀ g ∈ S, ∃ i j, IsUnit (((L g : Matrix n n A) - 1) i j)) := by
  obtain ⟨E, hE, chosen⟩ := finite_inverse_entries M faithful S hs hne
  obtain ⟨A, hA, contains, entries⟩ := finite_coefficient_ring generators fg E hE
  have inside : ∀ g i j, (M g).val i j ∈ A := fun g => entries _ (generated g)
  let L := liftRepresentation M A inside
  refine ⟨A, hA, L, liftRepresentation_entry M A inside, ?_⟩
  intro g hg
  obtain ⟨i, j, hi, hinv⟩ := chosen g hg
  let b : A := ⟨(((M g : Matrix n n K) - 1) i j)⁻¹, contains hi⟩
  have hsub : A.val (((L g : Matrix n n A) - 1) i j) =
      ((M g : Matrix n n K) - 1) i j := by
    rw [Matrix.sub_apply, map_sub, Matrix.sub_apply]
    have h1 : A.val ((1 : Matrix n n A) i j) = (1 : Matrix n n K) i j := by
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    rw [h1]
    rfl
  have hmul : b * (((L g : Matrix n n A) - 1) i j) = 1 := by
    apply Subtype.ext
    change A.val (b * (((L g : Matrix n n A) - 1) i j)) = A.val 1
    rw [map_mul, map_one, hsub]
    exact hinv
  exact ⟨i, j, ⟨⟨_, b, (mul_comm _ b).trans hmul, hmul⟩, rfl⟩⟩

end Q478.Cover
