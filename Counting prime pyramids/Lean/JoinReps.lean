import Mathlib

namespace Q404
open Finset

theorem thin_reps {N : ℕ} (g : Equiv.Perm (Fin N)) (U : Set (Fin N))
    (R : Finset (Fin N)) (v : Fin N) (hv : v ∈ R)
    (h : ∀ x ∈ U, ∃ t ∈ R, g.SameCycle x t) :
    ∃ T : Finset (Fin N), T ⊆ R ∧ v ∈ T ∧ (∀ x ∈ U, ∃ t ∈ T, g.SameCycle x t) ∧
      (∀ s ∈ T, ∀ t ∈ T, g.SameCycle s t → s = t) := by
  classical
  let good := fun T : Finset (Fin N) => v ∈ T ∧ (∀ x ∈ U, ∃ t ∈ T, g.SameCycle x t)
  let F := R.powerset.filter good
  have hr : R ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hv, h⟩
  obtain ⟨T, ht, hmin⟩ := F.exists_min_image Finset.card ⟨R,hr⟩
  obtain ⟨htR, hvt, hcov⟩ := mem_filter.mp ht
  have hs : T ⊆ R := mem_powerset.mp htR
  refine ⟨T, hs, hvt, hcov, ?_⟩
  have elim : ∀ s ∈ T, ∀ t ∈ T, g.SameCycle s t → s ≠ t → s = v := by
    intro s hst t htt he hne
    by_contra hv'
    have her : T.erase s ∈ F := by
      refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset s T).trans hs),
        mem_erase.mpr ⟨Ne.symm hv',hvt⟩, ?_⟩
      intro x hx
      obtain ⟨y,hy,hxy⟩ := hcov x hx
      by_cases e : y = s
      · subst y
        exact ⟨t,mem_erase.mpr ⟨Ne.symm hne, htt⟩,hxy.trans he⟩
      exact ⟨y,mem_erase.mpr ⟨e,hy⟩,hxy⟩
    exact (not_lt_of_ge (hmin _ her)) (card_erase_lt_of_mem hst)
  intro s hs' t ht' he
  by_contra hne
  exact hne ((elim s hs' t ht' he hne).trans (elim t ht' s hs' he.symm (Ne.symm hne)).symm)

end Q404

