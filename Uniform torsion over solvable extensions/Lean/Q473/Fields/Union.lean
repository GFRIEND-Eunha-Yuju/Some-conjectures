import Mathlib

namespace Q473.Fields

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {E : ℕ → IntermediateField K Ω}

/-- The supremum of an increasing tower is its set-theoretic union. -/
theorem mem_iSup_iff_exists_level (hE : Monotone E) (x : Ω) :
    x ∈ iSup E ↔ ∃ n, x ∈ E n := by
  have hd : Directed (· ≤ ·) E := fun i j =>
    ⟨max i j, hE (le_max_left i j), hE (le_max_right i j)⟩
  rw [← SetLike.mem_coe, IntermediateField.coe_iSup_of_directed hd, Set.mem_iUnion]
  rfl

/-- Finitely many coordinates descend to one level, including the empty tuple. -/
theorem tuple_mem_iSup_iff_exists_level {ι : Type*} [Finite ι]
    (hE : Monotone E) (x : ι → Ω) :
    (∀ i, x i ∈ iSup E) ↔ ∃ n, ∀ i, x i ∈ E n := by
  classical
  constructor
  · intro hx
    let _ := Fintype.ofFinite ι
    choose n hn using fun i => (mem_iSup_iff_exists_level hE (x i)).mp (hx i)
    refine ⟨Finset.univ.sup n, fun i => ?_⟩
    exact hE (Finset.le_sup (f := n) (Finset.mem_univ i)) (hn i)
  · rintro ⟨n, hn⟩ i
    exact (mem_iSup_iff_exists_level hE (x i)).mpr ⟨n, hn i⟩

theorem finite_subset_iSup_iff_exists_level (hE : Monotone E)
    {s : Set Ω} (hs : s.Finite) :
    s ⊆ ((iSup E : IntermediateField K Ω) : Set Ω) ↔ ∃ n, s ⊆ (E n : Set Ω) := by
  let _ := hs.fintype
  constructor
  · intro h
    obtain ⟨n, hn⟩ := (tuple_mem_iSup_iff_exists_level hE (fun x : s => x.val)).mp
      (fun x => h x.property)
    exact ⟨n, fun x hx => hn ⟨x, hx⟩⟩
  · rintro ⟨n, hn⟩ x hx
    exact (mem_iSup_iff_exists_level hE x).mpr ⟨n, hn hx⟩

theorem tuple_fixed_at_level {ι : Type*} [Finite ι] (hE : Monotone E)
    (x : ι → Ω) (hx : ∀ i, x i ∈ iSup E) :
    ∃ n, ∀ σ ∈ (E n).fixingSubgroup, ∀ i, σ (x i) = x i := by
  obtain ⟨n, hn⟩ := (tuple_mem_iSup_iff_exists_level hE x).mp hx
  exact ⟨n, fun σ hσ i =>
    (IntermediateField.mem_fixingSubgroup_iff (E n) σ).mp hσ (x i) (hn i)⟩

theorem tuple_mem_iSup_iff_fixed_at_level [IsGalois K Ω]
    {ι : Type*} [Finite ι] (hE : Monotone E) (x : ι → Ω) :
    (∀ i, x i ∈ iSup E) ↔
      ∃ n, ∀ σ ∈ (E n).fixingSubgroup, ∀ i, σ (x i) = x i := by
  refine ⟨tuple_fixed_at_level hE x, ?_⟩
  rintro ⟨n, hn⟩
  refine (tuple_mem_iSup_iff_exists_level hE x).mpr ⟨n, fun i => ?_⟩
  rw [← InfiniteGalois.fixedField_fixingSubgroup (E n)]
  exact (IntermediateField.mem_fixedField_iff _ _).mpr (fun σ hσ => hn σ hσ i)

end Q473.Fields
