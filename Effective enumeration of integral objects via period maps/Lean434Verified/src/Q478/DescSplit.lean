import Q478.DescField
import Q478.DescSplitJoin
import Q478.DescSplitNormal
import Q478.DescSplitRestrict
import Q478.DescSplitImages
import Mathlib.Data.Fintype.Option

namespace Q478.Desc

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (L : IntermediateField K Ω) [FiniteDimensional K L]
    {ι : Type*} [Finite ι] (E : ι → Type*) [∀ i, Field (E i)]
    [∀ i, Algebra K (E i)] [∀ i, FiniteDimensional K (E i)]

/-- Include the original field of definition even for an empty list of factors. -/
theorem uniform_normal_field :
    ∃ M : IntermediateField K Ω, L ≤ M ∧ FiniteDimensional K M ∧ Normal K M ∧
      ∀ i, ∀ e : E i →ₐ[K] Ω, e.fieldRange ≤ M := by
  letI := finite_field_embeddings K Ω E
  let F : Option (Σ i, E i →ₐ[K] Ω) → IntermediateField K Ω :=
    fun j => Option.elim j L (familyImages K Ω E)
  letI : ∀ j, FiniteDimensional K ↥(F j) := by
    intro j
    cases j with
    | none => exact (inferInstance : FiniteDimensional K L)
    | some p => exact familyImages_finiteDimensional K Ω E p
  letI := splitJoin_finite K Ω F
  obtain ⟨M, hM, hfin, hn⟩ := exists_finite_normal_overfield (⨆ j, F j)
  exact ⟨M, (le_iSup F none).trans hM, hfin, hn,
    fun i e => (le_iSup F (some ⟨i, e⟩)).trans hM⟩

/-- The family of isomorphism schemes need not be finite. Only the list
of possible residue fields is finite. Each selected point descends uniquely. -/
theorem uniform_isomorphism_points {J : Type*} (A : J → Type*)
    [∀ j, CommRing (A j)] [∀ j, Algebra K (A j)] (x : ∀ j, A j →ₐ[K] Ω)
    (listed : ∀ j, ∃ i, ∃ q : A j →ₐ[K] E i, ∃ e : E i →ₐ[K] Ω, e.comp q = x j) :
    ∃ M : IntermediateField K Ω, L ≤ M ∧ FiniteDimensional K M ∧ Normal K M ∧
      ∀ j, ∃! y : A j →ₐ[K] M, M.val.comp y = x j := by
  obtain ⟨M, hL, hfin, hn, he⟩ := uniform_normal_field L E
  refine ⟨M, hL, hfin, hn, fun j => (restrictPoint_existsUnique_iff M (x j)).mp ?_⟩
  intro a
  obtain ⟨i, q, e, h⟩ := listed j
  rw [← h]
  exact he i e ⟨q a, rfl⟩

end Q478.Desc
