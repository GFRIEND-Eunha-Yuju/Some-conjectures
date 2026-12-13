import Mathlib

namespace Smith

theorem joint_triple (N r s : ℕ) (hr : 0 < r) (hrs : r < s) (hs : s < N)
    (f : ℕ → ℂ) (M δ : ℝ) (h : ∀ i < N, ‖f i‖ ≤ M)
    (ht : ‖f 0 + f r + f s‖ ≤ (3-δ)*M) :
    ‖∑ i ∈ Finset.range N, f i‖ ≤ (N-δ)*M := by
  let A : Finset ℕ := {0, r, s}
  have h0r : 0 ≠ r := by omega
  have h0s : 0 ≠ s := by omega
  have hrs' : r ≠ s := by omega
  have hA : A ⊆ Finset.range N := by
    intro i hi
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hi
    exact Finset.mem_range.mpr (by omega)
  have cardA : A.card = 3 := by simp [A, h0r, h0s, hrs']
  have sumA : ∑ i ∈ A, f i = f 0 + f r + f s := by
    simp [A, h0r, h0s, hrs', add_assoc]
  have card : (((Finset.range N \ A).card : ℕ) : ℝ) + 3 = N := by
    have e := Finset.card_sdiff_add_card_eq_card hA
    rw [cardA, Finset.card_range] at e
    exact_mod_cast e
  rw [← Finset.sum_sdiff hA, sumA]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sum_le _ _).trans
    (Finset.sum_le_sum (fun i hi => h i (Finset.mem_range.mp
      (Finset.mem_sdiff.mp hi).1)))) ht).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact le_of_eq (by linear_combination M * card)

end Smith
