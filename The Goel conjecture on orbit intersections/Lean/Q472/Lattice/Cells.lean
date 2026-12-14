import Q472.Lattice.System

/-! Split an affine constraint system by the residues of both indices. -/

namespace Q472.Lattice

private def xRow (D i : ℕ) : Constraint := ⟨1, 0, i, D⟩
private def yRow (D j : ℕ) : Constraint := ⟨0, 1, j, D⟩

def cells (D : ℕ) (ws : List Constraint) : List (List Constraint) :=
  (List.range D).flatMap fun i =>
    (List.range D).map fun j => xRow D i :: yRow D j :: ws

private theorem residue_index (D : ℕ) (hD : 0 < D) (x : ℤ) :
    ∃ i ∈ List.range D, (D : ℤ) ∣ x - (i : ℤ) := by
  have hp : 0 < (D : ℤ) := by omega
  have hn := Int.emod_nonneg x (ne_of_gt hp)
  have hlt := Int.emod_lt_of_pos x hp
  refine ⟨(x % (D : ℤ)).toNat, List.mem_range.mpr (by omega), x / (D : ℤ), ?_⟩
  rw [Int.toNat_of_nonneg hn, Int.emod_def]
  ring

theorem cells_cover (D : ℕ) (hD : 0 < D) (ws : List Constraint) (x y : ℤ)
    (h : ∀ w ∈ ws, w.Holds x y) :
    ∃ cs ∈ cells D ws, ∀ w ∈ cs, w.Holds x y := by
  obtain ⟨i, hi, hx⟩ := residue_index D hD x
  obtain ⟨j, hj, hy⟩ := residue_index D hD y
  refine ⟨xRow D i :: yRow D j :: ws, ?_, ?_⟩
  · exact List.mem_flatMap.mpr ⟨i, hi, List.mem_map.mpr ⟨j, hj, rfl⟩⟩
  · intro w hw
    simp only [List.mem_cons] at hw
    rcases hw with rfl | rfl | hm
    · simpa [Constraint.Holds, xRow] using hx
    · simpa [Constraint.Holds, yRow] using hy
    · exact h w hm

theorem cells_subset (D : ℕ) (ws cs : List Constraint) (h : cs ∈ cells D ws) :
    ∀ w ∈ ws, w ∈ cs := by
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
  intro w hw
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)

private theorem cell_residues (D i j : ℕ) (ws : List Constraint) (x y : ℤ)
    (h : ∀ w ∈ xRow D i :: yRow D j :: ws, w.Holds x y) :
    (D : ℤ) ∣ x - (i : ℤ) ∧ (D : ℤ) ∣ y - (j : ℤ) := by
  constructor
  · simpa [Constraint.Holds, xRow] using h (xRow D i) (by simp)
  · simpa [Constraint.Holds, yRow] using h (yRow D j) (by simp)

theorem cells_congr (D : ℕ) (ws cs : List Constraint) (h : cs ∈ cells D ws)
    (x y u v : ℤ) (hxy : ∀ w ∈ cs, w.Holds x y) (huv : ∀ w ∈ cs, w.Holds u v) :
    ((D : ℤ) ∣ x - u) ∧ ((D : ℤ) ∣ y - v) := by
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
  obtain ⟨hx, hy⟩ := cell_residues D i j ws x y hxy
  obtain ⟨hu, hv⟩ := cell_residues D i j ws u v huv
  constructor
  · rw [show x - u = (x - (i : ℤ)) - (u - (i : ℤ)) by ring]
    exact dvd_sub hx hu
  · rw [show y - v = (y - (j : ℤ)) - (v - (j : ℤ)) by ring]
    exact dvd_sub hy hv

end Q472.Lattice
