import Q472.Presentation.Fair
import Q472.Presentation.Lists

/-!
# A single list of coordinates for the two orbits

The first successful search budget can exceed the certified depth. Every
stage is contained in the subgroup at a certified depth, since it contains
the seeds and is stable under both maps. Thus using the budget as depth
preserves the subgroup and avoids choosing a particular successful table.
-/

namespace Q472.Presentation.Common

open Q472.Geometry.Stable
open Q472.Presentation.Lists Q472.Presentation.Fair

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [IsNoetherian ℤ G]
variable (φ ψ : G →+ G) (seed : List G)

def chosenList : List G :=
  stageList φ ψ seed (firstBudget φ ψ seed.toFinset)

theorem seed_coords {x : G} (hx : x ∈ seed) :
    ∃ c, evaluate (chosenList φ ψ seed) c = x :=
  (range_stage φ ψ seed (firstBudget φ ψ seed.toFinset) x).mpr
    (seed_mem φ ψ seed.toFinset (List.mem_toFinset.mpr hx) _)

theorem range_at_certificate {n : ℕ}
    {c d : ↥(stages φ ψ seed.toFinset n) → ↥(stages φ ψ seed.toFinset n) → ℤ}
    (hn : n ≤ firstBudget φ ψ seed.toFinset)
    (hc : Certificate (stages φ ψ seed.toFinset n) φ c)
    (hd : Certificate (stages φ ψ seed.toFinset n) ψ d) (x : G) :
    (∃ a, evaluate (chosenList φ ψ seed) a = x) ↔
      x ∈ generated (stages φ ψ seed.toFinset n) := by
  have incl (k : ℕ) : ∀ y ∈ stages φ ψ seed.toFinset k,
      y ∈ generated (stages φ ψ seed.toFinset n) := by
    induction k with
    | zero =>
      intro y hy
      exact seed_mem φ ψ seed.toFinset hy n
    | succ k ih =>
      intro y hy
      rw [stages] at hy
      rcases Finset.mem_union.mp hy with h | h
      · exact ih y h
      rcases Finset.mem_union.mp h with hφ | hψ
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hφ
        exact maps_span ((certificate_iff _ φ).mp ⟨c, hc⟩) (ih z hz)
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hψ
        exact maps_span ((certificate_iff _ ψ).mp ⟨d, hd⟩) (ih z hz)
  have eq : generated (stages φ ψ seed.toFinset (firstBudget φ ψ seed.toFinset)) =
      generated (stages φ ψ seed.toFinset n) := by
    apply le_antisymm
    · unfold generated
      apply Submodule.span_le.mpr
      intro y hy
      exact incl (firstBudget φ ψ seed.toFinset) y hy
    · unfold generated
      apply Submodule.span_mono
      intro y hy
      exact stages_mono φ ψ seed.toFinset hn hy
  unfold chosenList
  rw [range_stage, eq]

theorem stable (c : Fin (chosenList φ ψ seed).length → ℤ) :
    (∃ d, evaluate (chosenList φ ψ seed) d = φ (evaluate (chosenList φ ψ seed) c)) ∧
    (∃ d, evaluate (chosenList φ ψ seed) d = ψ (evaluate (chosenList φ ψ seed) c)) := by
  obtain ⟨⟨n, a, b⟩, h⟩ := firstBudget_spec φ ψ seed.toFinset
  obtain ⟨hn, ha, hb⟩ := (mem_search φ ψ seed.toFinset).mp h
  have hcoord := range_at_certificate φ ψ seed hn ha hb
  have hx := (hcoord (evaluate (chosenList φ ψ seed) c)).mp ⟨c, rfl⟩
  exact ⟨(hcoord _).mpr (maps_span ((certificate_iff _ φ).mp ⟨_, ha⟩) hx),
    (hcoord _).mpr (maps_span ((certificate_iff _ ψ).mp ⟨_, hb⟩) hx)⟩

theorem orbits {p q t u : G} (hp : p ∈ seed) (hq : q ∈ seed)
    (ht : t ∈ seed) (hu : u ∈ seed) (i j : ℕ) :
    (∃ c, evaluate (chosenList φ ψ seed) c = (fun x => φ x + t)^[i] p) ∧
    (∃ d, evaluate (chosenList φ ψ seed) d = (fun x => ψ x + u)^[j] q) := by
  obtain ⟨⟨n, a, b⟩, h⟩ := firstBudget_spec φ ψ seed.toFinset
  obtain ⟨hn, ha, hb⟩ := (mem_search φ ψ seed.toFinset).mp h
  have hcoord := range_at_certificate φ ψ seed hn ha hb
  obtain ⟨hleft, hright⟩ := both_orbits_mem φ ψ seed.toFinset ha hb
    (List.mem_toFinset.mpr hp) (List.mem_toFinset.mpr hq)
    (List.mem_toFinset.mpr ht) (List.mem_toFinset.mpr hu) i j
  exact ⟨(hcoord _).mpr hleft, (hcoord _).mpr hright⟩

end Q472.Presentation.Common
