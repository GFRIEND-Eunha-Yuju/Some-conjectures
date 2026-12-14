import Mathlib

/-!
A single list of field elements for the univariate estimates. Each
coordinate contributes its powered bases, their ordered ratios and
all coefficients on the residue classes. Repetitions are harmless.
-/

namespace Q472.Univariate.EffectiveValues

variable {J K : Type*} [Field K] (d period : ℕ) (coords : List J)
    (bases : J → List Kˣ) (p : ℕ → J → Kˣ → ℕ → K)

def values : List K :=
  coords.flatMap fun j =>
    (bases j).flatMap fun a : Kˣ =>
      (a ^ period : Kˣ).val ::
        (((bases j).map fun z : Kˣ => (a ^ period / z ^ period : Kˣ).val) ++
         ((List.range period).flatMap fun b =>
           (List.range (d + 1)).map fun k => p b j (a ^ period) k))

theorem base_mem {j : J} {a : Kˣ} (hj : j ∈ coords) (ha : a ∈ bases j) :
    (a ^ period : Kˣ).val ∈ values d period coords bases p := by
  rw [values, List.mem_flatMap]
  refine ⟨j, hj, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨a, ha, ?_⟩
  exact List.mem_cons.mpr (Or.inl rfl)

theorem ratio_mem {j : J} {a z : Kˣ} (hj : j ∈ coords)
    (ha : a ∈ bases j) (hz : z ∈ bases j) :
    (a ^ period / z ^ period : Kˣ).val ∈ values d period coords bases p := by
  rw [values, List.mem_flatMap]
  refine ⟨j, hj, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨a, ha, ?_⟩
  rw [List.mem_cons, List.mem_append]
  refine Or.inr (Or.inl ?_)
  exact List.mem_map.mpr ⟨z, hz, rfl⟩

theorem coeff_mem {b k : ℕ} {j : J} {a : Kˣ} (hb : b < period)
    (hj : j ∈ coords) (ha : a ∈ bases j) (hk : k ≤ d) :
    p b j (a ^ period) k ∈ values d period coords bases p := by
  rw [values, List.mem_flatMap]
  refine ⟨j, hj, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨a, ha, ?_⟩
  rw [List.mem_cons, List.mem_append]
  refine Or.inr (Or.inr ?_)
  refine List.mem_flatMap.mpr ⟨b, List.mem_range.mpr hb, ?_⟩
  exact List.mem_map.mpr ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩

theorem coeff_mem_of_image {b k : ℕ} {j : J} {u : Kˣ} (hb : b < period)
    (hj : j ∈ coords) (hu : u ∈ (bases j).map (fun a => a ^ period)) (hk : k ≤ d) :
    p b j u k ∈ values d period coords bases p := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
  exact coeff_mem d period coords bases p hb hj ha hk

def terms : ℕ := (coords.map fun j => (bases j).length).sum

theorem length_le_terms {j : J} (hj : j ∈ coords) :
    (bases j).length ≤ terms coords bases := by
  induction coords with
  | nil => simp at hj
  | cons i coords ih =>
    have hsum : terms (i :: coords) bases = (bases i).length + terms coords bases := by
      simp [terms]
    rw [hsum]
    rcases List.mem_cons.mp hj with rfl | hj
    · exact Nat.le_add_right _ _
    · exact (ih hj).trans (Nat.le_add_left _ _)

end Q472.Univariate.EffectiveValues
