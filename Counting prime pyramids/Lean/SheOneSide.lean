import SheRobust
open Finset
namespace Q404

/-- A cut on the union of X with the complement of Y detects the required
one-sided expansion when all vertex degrees are close. -/
theorem one_sided_cut {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℝ) (hsymm : ∀ i j, A i j = A j i)
    (d t : ℝ) (hd : ∀ i, |(∑ j, A i j) - d| ≤ t)
    (hpos : ∀ i j, 0 ≤ A i j)
    (hcut : ∀ X Y : Finset ι, X.card ≤ Y.card → Fintype.card ι ≤ X.card + Y.card →
       3*t*X.card ≤ (∑ i ∈ X, ∑ j ∈ Y, A i j) + ∑ i ∈ Xᶜ, ∑ j ∈ Yᶜ, A i j) :
    ∀ X Y : Finset ι, Fintype.card ι ≤ X.card + Y.card →
      t/2 * (min X.card Y.card : ℕ) ≤ ∑ i ∈ X, ∑ j ∈ Y, A i j := by
  have ordered (X Y : Finset ι) (hx : X.card ≤ Y.card) (hxy : Fintype.card ι ≤ X.card + Y.card) :
      t/2 * X.card ≤ ∑ i ∈ X, ∑ j ∈ Y, A i j := by
    by_cases hx0 : X.card = 0
    · simp [card_eq_zero.mp hx0]
    obtain ⟨i, _⟩ := card_pos.mp (Nat.pos_of_ne_zero hx0)
    have hdt : 0 ≤ d+t := by
      have h1 := (abs_le.mp (hd i)).2
      have h2 : 0 ≤ ∑ j, A i j := sum_nonneg fun j _ => hpos i j
      linarith
    have lo : (X.card:ℝ) * (d - t) ≤ ∑ i ∈ X, ∑ j, A i j := by
      calc
        _ = ∑ _i ∈ X, (d - t) := by simp [mul_add, mul_sub]
        _ ≤ _ := sum_le_sum fun i _ => by linarith [(abs_le.mp (hd i)).1]
    have hi : (∑ j ∈ Yᶜ, ∑ i, A i j) ≤ (X.card:ℝ) * (d+t) := by
      calc
        _ ≤ ∑ _j ∈ Yᶜ, (d+t) := by
          apply sum_le_sum
          intro j _
          have e : (∑ i, A i j) = ∑ i, A j i := sum_congr rfl (fun i _ => hsymm i j)
          linarith [(abs_le.mp (hd j)).2]
        _ = (Yᶜ.card:ℝ) * (d+t) := by simp [mul_add, mul_sub]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (show Yᶜ.card ≤ X.card by
          have := card_compl_add_card Y
          omega)) hdt
    rw [sum_comm] at hi
    rw [← sum_add_sum_compl X (fun i => ∑ j ∈ Yᶜ, A i j)] at hi
    have el : (∑ i ∈ X, ∑ j, A i j) =
        (∑ i ∈ X, ∑ j ∈ Y, A i j) + ∑ i ∈ X, ∑ j ∈ Yᶜ, A i j := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => (sum_add_sum_compl Y (A i)).symm
    linarith only [lo, hi, el, hcut X Y hx hxy]
  intro X Y hxy
  rcases le_total X.card Y.card with hx|hy
  · rw [min_eq_left hx]
    exact ordered X Y hx hxy
  · rw [min_eq_right hy, sum_comm]
    exact (ordered Y X hy (by omega)).trans_eq (sum_congr rfl fun j _ =>
      sum_congr rfl fun i _ => hsymm j i)

end Q404

