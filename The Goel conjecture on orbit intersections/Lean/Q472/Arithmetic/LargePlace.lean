import Q472.Height.NumberField

/-!
The positive height of a non-torsion element ensures that the search
for a finite nonunit or a complex embedding of modulus above one succeeds.
-/

namespace Q472.Arithmetic.LargePlace

open NumberField

theorem exists_large {K : Type*} [Field K] [NumberField K]
    (x : Kˣ) (hx : ¬ IsOfFinOrder x) :
    (∃ v : NumberField.FinitePlace K, v (x : K) ≠ 1) ∨
    (∃ σ : K →+* ℂ, 1 < ‖σ (x : K)‖) := by
  by_contra! h
  obtain ⟨hfin, hemb⟩ := h
  have hinf (v : InfinitePlace K) : Real.posLog (v (x : K)) = 0 := by
    apply (Real.posLog_eq_zero_iff _).mpr
    rw [← InfinitePlace.norm_embedding_eq, abs_of_nonneg (norm_nonneg _)]
    exact hemb v.embedding
  have hp := Q472.Height.NumberField.height_pos_of_not_isOfFinOrder x hx
  rw [Q472.Height.NumberField.height, NumberField.logHeight₁_eq] at hp
  simp [hinf, hfin] at hp

end Q472.Arithmetic.LargePlace
