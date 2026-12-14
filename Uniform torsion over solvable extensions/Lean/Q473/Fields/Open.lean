import Q473.Fields.Basic
import Q473.Fields.Union

namespace Q473.Fields

/-- An open set containing the subgroup fixing the union of an increasing tower
contains the subgroup fixing some level, even if all levels are infinite. -/
theorem exists_level_of_open_superset {K Ω : Type*} [Field K] [Field Ω]
    [Algebra K Ω] [IsGalois K Ω] {E : ℕ → IntermediateField K Ω} (hE : Monotone E)
    {s : Set (Ω ≃ₐ[K] Ω)} (hs : IsOpen s)
    (hfix : ∀ σ ∈ (iSup E).fixingSubgroup, σ ∈ s) :
    ∃ n, ∀ σ ∈ (E n).fixingSubgroup, σ ∈ s := by
  classical
  let U : ℕ → Set (Ω ≃ₐ[K] Ω) := fun n => ((E n).fixingSubgroup : Set (Ω ≃ₐ[K] Ω))ᶜ
  have ho : ∀ n, IsOpen (U n) :=
    fun n => (InfiniteGalois.fixingSubgroup_isClosed (E n)).isOpen_compl
  have hm : Monotone U := by
    intro i j hij σ hi hj
    exact hi (IntermediateField.fixingSubgroup_le (hE hij) hj)
  have hd : Directed (· ⊆ ·) U := fun i j =>
    ⟨max i j, hm (le_max_left i j), hm (le_max_right i j)⟩
  have hc : sᶜ ⊆ ⋃ n, U n := by
    intro σ hσ
    by_contra h
    apply hσ
    apply hfix σ
    apply (IntermediateField.mem_fixingSubgroup_iff _ σ).mpr
    intro x hx
    obtain ⟨n, hn⟩ := (mem_iSup_iff_exists_level hE x).mp hx
    have hmem : σ ∈ (E n).fixingSubgroup := by
      by_contra hnot
      exact h (Set.mem_iUnion.mpr ⟨n, hnot⟩)
    exact (IntermediateField.mem_fixingSubgroup_iff (E n) σ).mp hmem x hn
  obtain ⟨n, hn⟩ := hs.isClosed_compl.isCompact.elim_directed_cover U ho hc hd
  refine ⟨n, fun σ hσ => ?_⟩
  by_contra hnot
  exact hn hnot hσ

theorem exists_level_fixing_of_open (K : Type*) [Field K] [CharZero K]
    {s : Set (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)} (hs : IsOpen s)
    (hfix : ∀ σ ∈ (solvableClosure K).fixingSubgroup, σ ∈ s) :
    ∃ h, ∀ σ ∈ (solvableLayer K h).fixingSubgroup, σ ∈ s :=
  exists_level_of_open_superset (solvableLayer_mono K) hs hfix

end Q473.Fields
