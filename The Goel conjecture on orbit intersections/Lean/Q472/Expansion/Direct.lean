import Mathlib.Basic.Complex.Basic
import Q472.Linear.Duals

/-!
Section 3. Independence of all coefficient vectors across primary spaces.
The spaces need not exhaust the ambient space. Each relation has finite
support, even when the families of spaces and vectors are infinite.
-/

namespace Q472.Expansion.Direct

variable {V ι : Type*} [AddCommGroup V] [Module ℂ V] {S : ι → Submodule ℂ V}

/-- A zero sum of vectors in independent submodules vanishes in each fibre. -/
theorem sum_fiber_eq_zero [DecidableEq ι] {α : Type*} (hS : iSupIndep S)
    (root : α → ι) (x : α → V) (hmem : ∀ t, x t ∈ S (root t))
    (s : Finset α) (hs : ∑ t ∈ s, x t = 0) (i : ι) :
    ∑ t ∈ s.filter (fun t => root t = i), x t = 0 := by
  apply (Submodule.disjoint_def.mp (hS i))
  · apply Submodule.sum_mem
    intro t ht
    rw [← (Finset.mem_filter.mp ht).2]
    exact hmem t
  · have hsplit := (Finset.sum_filter_add_sum_filter_not s (fun t => root t = i) x).trans hs
    have hneg := congrArg (fun z => z - ∑ t ∈ s.filter (fun t => ¬ root t = i), x t) hsplit
    simp only [add_sub_cancel_right, zero_sub] at hneg
    rw [hneg]
    apply Submodule.neg_mem
    apply Submodule.sum_mem
    intro t ht
    have hle : S (root t) ≤ ⨆ j, ⨆ (_ : j ≠ i), S j :=
      le_iSup_of_le (root t) (le_iSup_of_le (Finset.mem_filter.mp ht).2 le_rfl)
    exact hle (hmem t)

/-- Combine independent chains lying in independent primary spaces. -/
theorem linearIndependent_sigma {κ : ι → Type*} {v : (i : ι) → κ i → V}
    (hS : iSupIndep S) (hv : ∀ i, LinearIndependent ℂ (v i))
    (hmem : ∀ i j, v i j ∈ S i) :
    LinearIndependent ℂ (fun p : Sigma κ => v p.1 p.2) := by
  classical
  apply linearIndependent_iff'.mpr
  intro s c hs p hp
  obtain ⟨i, j⟩ := p
  have hfiber := sum_fiber_eq_zero hS (fun p : Sigma κ => p.1)
    (fun p => c p • v p.1 p.2) (fun p => (S p.1).smul_mem _ (hmem p.1 p.2)) s hs i
  obtain ⟨L, hL⟩ := Q472.Linear.Duals.exists_functional (hv i)
    (fun k => if k = j then 1 else 0)
  have heval := congrArg L hfiber
  have hij : (⟨i, j⟩ : Sigma κ) ∈ s.filter (fun p : Sigma κ => p.1 = i) :=
    Finset.mem_filter.mpr ⟨hp, rfl⟩
  rw [map_sum, map_zero, Finset.sum_eq_single (⟨i, j⟩ : Sigma κ)] at heval
  · simpa [map_smul, hL] using heval
  · rintro ⟨a, b⟩ hab hne
    have ha : a = i := (Finset.mem_filter.mp hab).2
    subst a
    have hb : b ≠ j := by
      intro h
      exact hne (by rw [h])
    simp [map_smul, hL, hb]
  · intro h
    exact (h hij).elim

end Q472.Expansion.Direct
