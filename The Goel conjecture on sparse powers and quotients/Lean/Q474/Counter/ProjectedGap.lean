import Q474.Counter.TimeHeight

/-! An exponential support with at least two distinct projected exponents
has positive slope. The time loss enters only the logarithmic coefficient. -/

open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

namespace Q474.Counter
variable {K α : Type} [Field K] [NumberField K] [Fintype α]

theorem projected_height_pos (g : α → K) (hg : ∀ i, g i ≠ 0)
    (hind : ∀ a : α → ℤ, a ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, g i ^ a i) ^ m))
    (S : Finset (Option α → ℤ)) (hS : 1 < (S.image (fun w => w ∘ some)).card) :
    0 < projectiveHeight (fun u : ↥S => ∏ j, g j ^ u.val (some j)) := by
  rw [projected_support_height]
  obtain ⟨u,hu,w,hw,hne⟩ := Finset.one_lt_card.mp hS
  have hn : (∏ j, g j ^ w j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hg j)
  have h := positive_slope _ (hind (u - w) (sub_ne_zero.mpr hne))
  simp only [Pi.sub_apply, zpow_sub₀ (hg _), Finset.prod_div_distrib] at h
  exact h.trans_le (ratio_bound
    (fun i : ↥(S.image (fun a => a ∘ some)) => ∏ j, g j ^ i.val j) ⟨u,hu⟩ ⟨w,hw⟩ hn)

theorem projected_gap (slope degree loss cost rate logCost fixedCost scale : ℝ)
    (b c m : ℕ) (hm : cutoff b c < m) (hscale : 0 < scale)
    (hslope : 1 ≤ scale * (slope - 2 * rate))
    (hb : scale * (degree + 2 * logCost) ≤ b)
    (hc : scale * (2 * (fixedCost + cost)) ≤ c)
    (hloss : loss ≤ rate * m + logCost * Real.log m + fixedCost) :
    2 * (loss + cost) + degree * Real.log m < (m : ℝ) * slope := by
  have h := scaled_cutoff b c m hm _ _ _ scale hscale hslope hb hc
  linarith only [h,hloss]

end Q474.Counter
