import Mathlib
import Q472.Linear.Chain
import Q472.Linear.Duals

/-!
Section 3. Independence of all nonzero chains over the chosen splitting field.
Neither the ambient space nor the family of roots needs a finiteness hypothesis.
-/

namespace Q472.Spectrum.Independent

section Direct

variable {K ι V : Type*} [Field K] [AddCommGroup V] [Module K V] {S : ι → Submodule K V}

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
    (hS : iSupIndep S) (hv : ∀ i, LinearIndependent K (v i))
    (hmem : ∀ i j, v i j ∈ S i) :
    LinearIndependent K (fun p : Sigma κ => v p.1 p.2) := by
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

end Direct

section Primary

variable {K ι V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A primary decomposition supplies independent subspaces for all chains,
even when their lengths differ. -/
theorem exists_independent (A : Module.End K V) (a : ι → K) (d : ι → ℕ)
    (x : ι → V) (ha : Function.Injective a)
    (hx : ∀ i, ((A - a i • 1) ^ (d i + 1)) (x i) = 0) :
    ∃ S : ι → Submodule K V, iSupIndep S ∧
      ∀ i (j : Fin (d i + 1)), ((A - a i • 1) ^ j.val) (x i) ∈ S i := by
  refine ⟨A.maxGenEigenspace ∘ a, A.independent_maxGenEigenspace.comp ha, ?_⟩
  intro i j
  apply (A.mem_maxGenEigenspace (a i) _).2
  refine ⟨d i + 1, ?_⟩
  rw [← Module.End.mul_apply, ← pow_add, Nat.add_comm (d i + 1) j.val,
    pow_add, Module.End.mul_apply, hx i, map_zero]

end Primary

/-- Join the chains after independently truncating each at its last nonzero term. -/
theorem independent {K ι V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (A : Module.End K V) (a : ι → K) (x : ι → V) (d : ι → ℕ)
    (ha : Function.Injective a)
    (hlast : ∀ i, ((A - a i • 1) ^ d i) (x i) ≠ 0)
    (hnext : ∀ i, ((A - a i • 1) ^ (d i + 1)) (x i) = 0) :
    LinearIndependent K (fun p : Sigma (fun i => Fin (d i + 1)) =>
      ((A - a p.1 • 1) ^ p.2.val) (x p.1)) := by
  obtain ⟨S, hS, hmem⟩ := exists_independent A a d x ha hnext
  refine linearIndependent_sigma (κ := fun i => Fin (d i + 1))
    (v := fun i j => ((A - a i • 1) ^ j.val) (x i)) hS ?_ hmem
  intro i
  exact Q472.Linear.Chain.linearIndependent_pow_apply (A - a i • 1)
    (x i) (d i) (hlast i) (hnext i)

end Q472.Spectrum.Independent
