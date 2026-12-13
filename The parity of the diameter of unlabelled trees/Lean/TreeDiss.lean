import TreeBase

/- Plan: telescope in height before summing size. This avoids expanding triple
   sums into diagonals and two triangular regions. Use one reflection lemma
   for the two cross terms, and test by kernel replay of the identity. -/
namespace Walsh
open Finset
noncomputable section

private def layer (h n : ℕ) := ∑ i ∈ range h, rHeight n i
private def pairs (n : ℕ) (f g : ℕ → ℝ) :=
  ∑ k ∈ range (n+1), f k * g (n-k)

private theorem pairs_comm (n : ℕ) (f g : ℕ → ℝ) :
    pairs n f g = pairs n g f := by
  unfold pairs
  rw [← Finset.sum_range_reflect (fun k => f k * g (n-k))]
  refine sum_congr rfl ?_
  intro k hk
  have h : k ≤ n := by simpa using hk
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self h, mul_comm]

private theorem pair_step (n h : ℕ) :
    pairs n (layer (h+1)) (layer (h+1)) =
    pairs n (layer h) (layer h) +
    2 * pairs n (layer (h+1)) (fun k => rHeight k h) -
    pairs n (fun k => rHeight k h) (fun k => rHeight k h) := by
  have hc := pairs_comm n (layer h) (fun k => rHeight k h)
  rw [show (2:ℝ) = 1+1 by norm_num, add_mul, one_mul]
  have he : pairs n (layer (h+1)) (fun k => rHeight k h) =
      pairs n (layer h) (fun k => rHeight k h) +
      pairs n (fun k => rHeight k h) (fun k => rHeight k h) := by
    unfold pairs
    rw [← sum_add_distrib]
    refine sum_congr rfl ?_
    intro k _
    simp only [layer, sum_range_succ, add_mul]
  rw [he, hc]
  have step : pairs n (layer (h+1)) (layer (h+1)) =
      pairs n (layer h) (layer h) + pairs n (layer h) (fun k => rHeight k h) +
      pairs n (fun k => rHeight k h) (layer h) +
      pairs n (fun k => rHeight k h) (fun k => rHeight k h) := by
    unfold pairs
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro k _
    simp only [layer, sum_range_succ]
    ring
  rw [step, hc]
  ring

private theorem dis_partial (n h : ℕ) :
    2 * ((∑ i ∈ range h, bHeight n i) + ∑ i ∈ range (h+1), cHeight n i) =
    2 * layer (h+1) n + (if Even n then layer h (n/2) else 0) -
    pairs n (layer h) (layer h) := by
  induction h with
  | zero => simp [pairs, layer, cHeight]
  | succ h ih =>
    have hb : 2 * bHeight n h =
        pairs n (fun k => rHeight k h) (fun k => rHeight k h) +
        (if Even n then rHeight (n/2) h else 0) := by
      unfold bHeight pairs
      ring
    have hc : cHeight n (h+1) = rHeight n (h+1) -
        pairs n (layer (h+1)) (fun k => rHeight k h) := by
      simp [cHeight, pairs, layer, mul_comm]
    have hl (m j : ℕ) : layer (j+1) m = layer j m + rHeight m j := sum_range_succ _ _
    rw [sum_range_succ, sum_range_succ (f := cHeight n) (n := h+1), hc,
      hl n (h+1), hl (n/2) h, pair_step]
    by_cases he : Even n <;> simp only [he, ↓reduceIte] at ih hb ⊢ <;> linarith only [ih, hb]

private theorem layer_full {n k : ℕ} (hk : k ≤ n) : layer (n+1) k = r k := by
  unfold layer r
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ hk))
  intro i _ hi
  simp only [mem_range] at hi
  exact rHeight_eq_zero k i (by omega)

theorem dissymmetry (n : ℕ) :
    2 * u n = 2 * r n + (if Even n then r (n/2) else 0) -
      ∑ k ∈ range (n+1), r k * r (n-k) := by
  have he := dis_partial n (n+1)
  have hp : pairs n (layer (n+1)) (layer (n+1)) = pairs n r r := by
    unfold pairs
    refine sum_congr rfl ?_
    intro k hk
    rw [layer_full (show k ≤ n by simpa using hk), layer_full (Nat.sub_le n k)]
  have hz : cHeight n (n+1) = 0 := by
    simp [cHeight, rHeight_eq_zero n (n+1) (by omega),
      show ∀ k, rHeight (n-k) n = 0 from fun k => rHeight_eq_zero _ _ (Nat.sub_le _ _)]
  rw [hp, layer_full (show n/2 ≤ n by omega),
    show layer (n+1+1) n = r n from layer_full (by omega),
    sum_range_succ (f := cHeight n) (n := n+1), hz, add_zero] at he
  exact he
end
end Walsh

