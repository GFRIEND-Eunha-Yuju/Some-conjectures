import Mathlib

namespace Q404

open Finset

theorem minor_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h : ∀ i j, 0 ≤ A i j)
    (t : Finset (Fin n)) (τ : Equiv.Perm (Fin n)) (e : Fin (n - t.card) ≃ ↥(tᶜ)) :
    (∑ σ : Equiv.Perm (Fin n) with ∀ i ∈ t, σ i = τ i, ∏ i, A i (σ i)) ≤
    (∏ i ∈ t, A i (τ i)) * (Matrix.of fun i j => A (e i) (τ (e j))).permanent := by
  classical
  let S := univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ i ∈ t, σ i = τ i)
  have fix (σ : ↥S) : ∀ i ∈ t, σ.val i = τ i := (mem_filter.mp σ.property).2
  have mem (σ : ↥S) (i : Fin (n - t.card)) : τ.symm (σ.val (e i)) ∈ tᶜ := by
    rw [mem_compl]
    intro bad
    have eq := fix σ _ bad
    rw [τ.apply_symm_apply] at eq
    exact (mem_compl.mp (e i).property) (σ.val.injective eq ▸ bad)
  let f (σ : ↥S) (i : Fin (n - t.card)) := e.symm ⟨_, mem σ i⟩
  have app (σ : ↥S) (i : Fin (n - t.card)) : τ (e (f σ i)) = σ.val (e i) := by
    simp [f]
  have inj (σ : ↥S) : Function.Injective (f σ) := by
    intro i j eq
    have eq' := app σ i
    rw [eq, app] at eq'
    exact e.injective (Subtype.ext (σ.val.injective eq'.symm))
  let F (σ : ↥S) := Equiv.ofBijective (f σ) (Finite.injective_iff_bijective.mp (inj σ))
  have Fi : Function.Injective F := by
    intro σ ρ eq
    apply Subtype.ext
    apply Equiv.ext
    intro i
    by_cases hi : i ∈ t
    · exact (fix σ i hi).trans (fix ρ i hi).symm
    obtain ⟨j,hj⟩ := e.surjective ⟨i,mem_compl.mpr hi⟩
    have hji : (e j).val = i := congrArg Subtype.val hj
    rw [← hji, ← app σ, ← app ρ]
    exact congrArg (fun p : Equiv.Perm (Fin (n - t.card)) => τ (e (p j))) eq
  let g (p : Equiv.Perm (Fin (n - t.card))) := ∏ i, A (e i) (τ (e (p i)))
  rw [← Matrix.permanent_transpose, Matrix.permanent]
  change (∑ σ ∈ S, ∏ i, A i (σ i)) ≤ (∏ i ∈ t, A i (τ i)) * ∑ p, g p
  rw [← sum_attach]
  refine le_trans (b := (∏ i ∈ t, A i (τ i)) * ∑ p ∈ S.attach.image F, g p) ?_
    (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _) (by
      intro p _ _
      exact prod_nonneg fun i _ => h _ _)) (prod_nonneg fun i _ => h _ _))
  rw [sum_image Fi.injOn, mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro σ _
  rw [← prod_mul_prod_compl t]
  congr 1
  · exact prod_congr rfl fun i hi => congrArg (A i) (fix σ i hi)
  · symm
    apply prod_bij (fun i _ => (e i).val)
    · exact fun i _ => (e i).property
    · exact fun i _ j _ hij => e.injective (Subtype.ext hij)
    · intro i hi
      exact ⟨e.symm ⟨i,hi⟩, mem_univ _, by simp⟩
    · exact fun i _ => congrArg (A (e i)) (app σ i)

end Q404

