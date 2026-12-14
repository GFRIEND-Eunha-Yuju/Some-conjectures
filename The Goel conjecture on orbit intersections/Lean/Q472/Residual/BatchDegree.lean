import Q472.Residual.Degree

/-!
One computable degree bound covers both cross evaluations of every root
pair and the encoded polynomial attached to every root on either side.
-/

namespace Q472.Residual.BatchDegree

variable {I J K : Type*}

def bound (us : List I) (vs : List J) (p q : I → J → List K)
    (r : I ⊕ J → List K) : ℕ :=
  Degree.maximum
    ((us.flatMap fun i => vs.flatMap fun j => [p i j, q i j]) ++
      ((us.map fun i => r (.inl i)) ++ (vs.map fun j => r (.inr j))))

theorem bound_spec [Field K] (us : List I) (vs : List J)
    (p q : I → J → List K) (r : I ⊕ J → List K)
    (hu : ∀ i, i ∈ us) (hv : ∀ j, j ∈ vs) :
    (∀ i j, (FieldModel.Lists.poly (p i j)).natDegree ≤ bound us vs p q r) ∧
    (∀ i j, (FieldModel.Lists.poly (q i j)).natDegree ≤ bound us vs p q r) ∧
    ∀ z, (FieldModel.Lists.poly (r z)).natDegree ≤ bound us vs p q r := by
  unfold bound
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    apply Degree.le_maximum
    exact List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr
      ⟨i, hu i, List.mem_flatMap.mpr ⟨j, hv j, by simp⟩⟩))
  · intro i j
    apply Degree.le_maximum
    exact List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr
      ⟨i, hu i, List.mem_flatMap.mpr ⟨j, hv j, by simp⟩⟩))
  · intro z
    apply Degree.le_maximum
    apply List.mem_append.mpr
    right
    apply List.mem_append.mpr
    cases z with
    | inl i => exact Or.inl (List.mem_map.mpr ⟨i, hu i, rfl⟩)
    | inr j => exact Or.inr (List.mem_map.mpr ⟨j, hv j, rfl⟩)

end Q472.Residual.BatchDegree
