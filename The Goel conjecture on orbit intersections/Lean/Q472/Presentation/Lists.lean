import Q472.Geometry.Stable

/-!
# Integer coordinates at a certified depth

The list keeps duplicates and fixes the ordering of the columns without
requiring an ordering of the point group. Passing to a finset recovers the
sets used by the stabilization test. Evaluation of a coefficient vector has
exactly the subgroup at the chosen depth as its range.
-/

namespace Q472.Presentation.Lists

open Q472.Geometry.Stable

variable {G : Type*} [AddCommGroup G]

def stageList (φ ψ : G →+ G) (seed : List G) : ℕ → List G
  | 0 => seed
  | n + 1 =>
    let l := stageList φ ψ seed n
    l ++ (l.map φ ++ l.map ψ)

def evaluate (l : List G) : (Fin l.length → ℤ) →+ G where
  toFun c := ∑ i, c i • l.get i
  map_zero' := by simp
  map_add' := by
    intro c d
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem evaluate_single (l : List G) (i : Fin l.length) :
    evaluate l (Pi.single i (1 : ℤ)) = l.get i := by
  change (∑ j : Fin l.length, (Pi.single i (1 : ℤ) : Fin l.length → ℤ) j • l.get j) =
    l.get i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

variable [DecidableEq G]

theorem mem_stageList (φ ψ : G →+ G) (seed : List G) (n : ℕ) (x : G) :
    x ∈ stageList φ ψ seed n ↔ x ∈ stages φ ψ seed.toFinset n := by
  induction n generalizing x with
  | zero => simp [stageList, stages]
  | succ n ih =>
    simp only [stageList, stages, List.mem_append, List.mem_map,
      Finset.mem_union, Finset.mem_image, ih]

theorem stageList_toFinset (φ ψ : G →+ G) (seed : List G) (n : ℕ) :
    (stageList φ ψ seed n).toFinset = stages φ ψ seed.toFinset n := by
  ext x
  rw [List.mem_toFinset, mem_stageList]

theorem range_iff (l : List G) (x : G) :
    (∃ c, evaluate l c = x) ↔ x ∈ generated l.toFinset := by
  constructor
  · rintro ⟨c, rfl⟩
    change (∑ i, c i • l.get i) ∈ generated l.toFinset
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    exact mem_generated (List.mem_toFinset.mpr (List.mem_iff_get.mpr ⟨i, rfl⟩))
  · intro hx
    have hle : generated l.toFinset ≤ LinearMap.range (evaluate l).toIntLinearMap := by
      unfold generated
      apply Submodule.span_le.mpr
      intro y hy
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hy)
      exact ⟨Pi.single i (1 : ℤ), evaluate_single l i⟩
    exact hle hx

theorem range_stage (φ ψ : G →+ G) (seed : List G) (n : ℕ) (x : G) :
    (∃ c, evaluate (stageList φ ψ seed n) c = x) ↔
      x ∈ generated (stages φ ψ seed.toFinset n) := by
  rw [range_iff, stageList_toFinset]

end Q472.Presentation.Lists
