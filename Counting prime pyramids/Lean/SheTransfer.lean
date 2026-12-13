import SheOneSide
import SheBound
namespace Q404
open Filter

theorem suffix_of_cut (edges : ∀ n : ℕ, Finset (Fin n) → ℕ)
    (hport : ∃ N0 : ℕ, 256 ≤ N0 ∧ ∀ n : ℕ, N0 ≤ n → ∀ W : Finset (Fin n),
       (n : ℝ) / (5 * Real.log n) * min (W.card:ℝ) ((n:ℝ) - W.card) ≤ (edges n W:ℝ))
    (hcount : ∀ n h : ℕ, h ≤ n → ∀ X Y : Finset (Fin (n-h)),
       X.card ≤ Y.card → n-h ≤ X.card+Y.card →
       ∃ W : Finset (Fin (2*n)), (X.card:ℝ) ≤ min (W.card:ℝ) (↑(2*n:ℕ) - (W.card:ℝ)) ∧
       (edges (2*n) W:ℝ) ≤ (∑ i ∈ X, ∑ j ∈ Y, suffix n h i j) +
          (∑ i ∈ Xᶜ, ∑ j ∈ Yᶜ, suffix n h i j) + 2*(h:ℝ)*X.card) :
    ∀ᶠ n in atTop, SuffixBound n := by
  obtain ⟨N0,hN,hport⟩ := hport
  filter_upwards [eventually_ge_atTop N0] with n hn
  intro h hh hm d hd X Y hxy
  have hlg : 0 < Real.log (2*n:ℕ) := Real.log_pos (by exact_mod_cast (show 1 < 2*n by omega))
  let t : ℝ := (2*n:ℕ)/(20*Real.log (2*n:ℕ))
  have heq : (2*n:ℕ)/(40*Real.log (2*n:ℕ)) = t / 2 := by unfold t; ring
  rw [heq]
  refine one_sided_cut (suffix n h) ?_ d t hd ?_ ?_ X Y (by simpa using hxy)
  · intro i j
    unfold suffix
    rw [add_comm (2*(h+i.val)) (2*(h+j.val))]
  · intro i j
    unfold suffix
    split <;> norm_num
  · intro S T hst hst'
    obtain ⟨W, hW, hW'⟩ := hcount n h hh S T hst (by simpa using hst')
    have h1 := hport (2*n) (by omega) W
    have h2 := (mul_le_mul_of_nonneg_left hW (show (0:ℝ) ≤ (2*n:ℕ)/(5*Real.log (2*n:ℕ)) by positivity)).trans (h1.trans hW')
    have h3 := mul_le_mul_of_nonneg_right hm (show (0:ℝ) ≤ S.card by positivity)
    have h4 : (2*n:ℕ)/(5*Real.log (2*n:ℕ)) = 4*t := by unfold t; ring
    rw [h4] at h2
    change 2*(h:ℝ)*S.card ≤ t*S.card at h3
    linarith only [h2,h3]
end Q404
