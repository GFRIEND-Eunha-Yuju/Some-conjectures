import HamiltonBase
namespace Q404
open Finset
open scoped Classical
variable {α : Type} [Fintype α]

def SheCut (E : α → α → Prop) (d : ℝ) : Prop :=
  ∀ X Y : Finset α, Fintype.card α ≤ X.card + Y.card →
    d * (min X.card Y.card : ℕ) ≤ ∑ i ∈ X, ∑ j ∈ Y, if E i j then (1 : ℝ) else 0

theorem SheCut.flip {E : α → α → Prop} {d : ℝ} (h : SheCut E d) : SheCut (Function.swap E) d := by
  intro X Y hxy
  rw [sum_comm, min_comm]
  exact h Y X (by omega)

theorem SheCut.robust {E : α → α → Prop} {d ν τ : ℝ}
    (h : SheCut E d) (hd : 0 ≤ d) (hn : 0 ≤ ν)
    (hscale : 2 * ν * Fintype.card α ≤ d * τ) : Robust E ν τ := by
  classical
  intro X hx hx'
  let n : ℝ := Fintype.card α
  let f (j : α) : ℝ := (X.filter fun i => E i j).card
  let G := univ.filter fun j => ν * n ≤ f j
  change (X.card : ℝ) + ν * n ≤ G.card
  by_contra! hfail
  have hnn : 0 ≤ n := by unfold n; positivity
  have hcap : ∀ Y : Finset α, ∑ j ∈ Y, f j ≤ Y.card * n := by
    intro Y
    calc
      _ ≤ ∑ _j ∈ Y, n := by
        apply sum_le_sum
        intro i _
        unfold f n
        exact_mod_cast card_le_univ _
      _ = _ := by simp
  have hlo : ∀ Y : Finset α, Fintype.card α ≤ X.card + Y.card →
      τ * n ≤ Y.card → 2 * ν * n * n ≤ ∑ j ∈ Y, f j := by
    intro Y hy hy'
    have h1 := h X Y hy
    rw [sum_comm] at h1
    have h2 : τ * n ≤ (min X.card Y.card : ℕ) := by
      rw [Nat.cast_min]
      exact le_min hx hy'
    have h3 := mul_le_mul_of_nonneg_left h2 hd
    have h4 := mul_le_mul_of_nonneg_right hscale hnn
    change 2 * ν * n * n ≤ d * τ * n at h4
    refine le_trans (by linarith : 2 * ν * n * n ≤ d * (min X.card Y.card : ℕ)) (h1.trans ?_)
    exact le_of_eq (sum_congr rfl (fun j _ => by simp [f, ← sum_filter]))
  have hsub : ∀ Y : Finset α, Y.card ≤ X.card → τ * n ≤ (Yᶜ.card : ℝ) := by
    intro Y hY
    have hy : (Y.card : ℝ) ≤ X.card := by exact_mod_cast hY
    have hc : (Yᶜ.card : ℝ) + Y.card = n := by
      unfold n
      exact_mod_cast card_compl_add_card Y
    change (X.card : ℝ) ≤ (1-τ)*n at hx'
    linarith
  have hbad : ∑ j ∈ Gᶜ, f j ≤ ν * n * n := by
    calc
      _ ≤ ∑ _j ∈ Gᶜ, ν*n := by
        apply sum_le_sum
        intro j hj
        exact le_of_not_ge (fun hge => mem_compl.mp hj (mem_filter.mpr ⟨mem_univ _, hge⟩))
      _ = ν*n*(Gᶜ.card : ℝ) := by simp [mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by unfold n; exact_mod_cast card_le_univ _) (mul_nonneg hn hnn)
  have hpos : 0 < n := by
    by_contra! hh
    have hhx : (X.card : ℝ) ≤ n := by unfold n; exact_mod_cast card_le_univ _
    have : (0:ℝ) ≤ G.card := by positivity
    rw [show n = 0 by linarith, mul_zero] at hfail
    linarith
  rcases le_total X.card G.card with hX|hG
  · obtain ⟨T, hT, hTx⟩ := exists_subset_card_eq hX
    have hL := hlo Tᶜ (by have := card_compl_add_card T; omega) (hsub T hTx.le)
    have hhi := hcap (G \ T)
    have hcard : ((G \ T).card : ℝ) < ν*n := by
      rw [card_sdiff_of_subset hT, Nat.cast_sub (card_le_card hT), hTx]
      linarith
    have hsplit : ∑ j ∈ Tᶜ, f j = (∑ j ∈ Gᶜ, f j) + ∑ j ∈ G \ T, f j := by
      have heq : Tᶜ = Gᶜ ∪ (G \ T) := by ext i; simp; grind
      rw [heq, sum_union (by rw [disjoint_left]; simp; grind)]
    linarith [mul_lt_mul_of_pos_right hcard hpos]
  · have hL := hlo Gᶜ (by have := card_compl_add_card G; omega) (hsub G hG)
    have hlt : 0 < ν*n := by
      by_contra! hle
      have he : ν*n = 0 := by linarith [mul_nonneg hn hnn]
      have hgu : G = univ := by ext j; simp [G, he, f]
      have : X.card ≤ G.card := hgu.symm ▸ card_le_univ X
      have : (X.card : ℝ) ≤ G.card := by exact_mod_cast this
      linarith
    linarith [mul_pos hlt hpos]
end Q404

