import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Data.Set.Finite.Basic

namespace Q478.Cover

variable {G n K : Type*} [Group G] [Fintype n] [DecidableEq n] [Field K]

theorem nonzero_difference_entry (ρ : G →* (Matrix n n K)ˣ)
    (hρ : Function.Injective ρ) (g : G) (hg : g ≠ 1) :
    ∃ i j, ((ρ g : Matrix n n K) - 1) i j ≠ 0 := by
  classical
  by_contra h
  apply hg
  apply hρ
  rw [map_one]
  apply Units.ext
  change (ρ g : Matrix n n K) = 1
  apply sub_eq_zero.mp
  apply Matrix.ext
  intro i j
  exact Classical.byContradiction (fun hij => h ⟨i, j, hij⟩)

/-- Adjoin one inverse per forbidden element, independent of the matrix size. -/
theorem finite_inverse_entries (ρ : G →* (Matrix n n K)ˣ)
    (hρ : Function.Injective ρ) (S : Set G) (hS : S.Finite)
    (hne : ∀ g ∈ S, g ≠ 1) :
    ∃ E : Set K, E.Finite ∧ ∀ g ∈ S, ∃ i j,
      (((ρ g : Matrix n n K) - 1) i j)⁻¹ ∈ E ∧
      (((ρ g : Matrix n n K) - 1) i j)⁻¹ * (((ρ g : Matrix n n K) - 1) i j) = 1 := by
  classical
  letI := hS.fintype
  have entries : ∀ g : S, ∃ i j, ((ρ g.val : Matrix n n K) - 1) i j ≠ 0 :=
    fun g => nonzero_difference_entry ρ hρ g.val (hne g.val g.property)
  let row := fun g : S => (entries g).choose
  let col := fun g : S => (entries g).choose_spec.choose
  refine ⟨Set.range (fun g : S =>
    (((ρ g.val : Matrix n n K) - 1) (row g) (col g))⁻¹), Set.finite_range _, ?_⟩
  intro g hg
  let x : S := ⟨g, hg⟩
  exact ⟨row x, col x, ⟨x, rfl⟩, inv_mul_cancel₀ (entries x).choose_spec.choose_spec⟩

end Q478.Cover
