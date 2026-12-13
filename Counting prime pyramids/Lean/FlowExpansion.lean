import Mathlib

namespace Q404

/-- Enlarge the smaller set once, paying only the degree bound on the added rows. -/
theorem flowExpansion {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℝ) (c D η : ℝ) (ha : ∀ i j, 0 ≤ A i j) (hc : 0 < c) (hD : 0 < D)
    (hr : ∀ i, ∑ j, A i j ≤ (1+η)*D)
    (hexp : ∀ X Y : Finset ι, Fintype.card ι ≤ X.card + Y.card →
      c*D*(min X.card Y.card : ℕ) ≤ ∑ i ∈ X, ∑ j ∈ Y, A i j)
    (X Y : Finset ι) (hxy : X.card ≤ Y.card) :
    c*D*X.card - max ((Yᶜ.card : ℝ)-X.card) 0*(1+η)*D ≤ ∑ i ∈ X, ∑ j ∈ Y, A i j := by
  have htotal : Yᶜ.card + Y.card = Fintype.card ι := by
    rw [Finset.card_compl]
    exact Nat.sub_add_cancel (Finset.card_le_univ _)
  obtain ⟨Z, hxz, _, hz⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ X) (le_max_left X.card Yᶜ.card)
    (max_le (Finset.card_le_univ X) (Finset.card_le_univ Yᶜ) |>.trans (Finset.card_univ.symm.le))
  have h1 : c*D*X.card ≤ ∑ i ∈ Z, ∑ j ∈ Y, A i j := by
    refine le_trans ?_ (hexp Z Y (by omega))
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_min (Finset.card_le_card hxz) hxy))
      (mul_pos hc hD).le
  have h2 : ∑ i ∈ Z \ X, ∑ j ∈ Y, A i j ≤ max ((Yᶜ.card : ℝ)-X.card) 0*(1+η)*D := by
    calc
      _ ≤ ∑ _i ∈ Z \ X, (1+η)*D := by
        refine Finset.sum_le_sum fun i _ => le_trans ?_ (hr i)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Y) fun j _ _ => ha i j
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hxz,
          Nat.cast_sub (Finset.card_le_card hxz), hz, Nat.cast_max]
        rcases le_total (X.card : ℝ) (Yᶜ.card : ℝ) with h|h
        · rw [max_eq_right h, max_eq_left (sub_nonneg.mpr h), mul_assoc]
        · rw [max_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_self, mul_assoc]
  have h3 := Finset.sum_sdiff hxz (f := fun i => ∑ j ∈ Y, A i j)
  linarith

end Q404
