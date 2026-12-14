import Mathlib

/-! # The fixed-field cost and the pluricanonical height contradiction -/

open Filter

namespace Q473.Height

variable {ι : Type*} {l : Filter ι} {H : ι → ℝ}

/-- For a fixed field the constant rate 1 suffices, even for arbitrary
    multipliers depending on the rate. -/
theorem fixed_field_cost (hlim : Tendsto H l atTop) (cost : ℝ → ℝ) :
    ∃ r : ι → ℝ, (∀ i, 0 < r i) ∧
      ∀ C : ℝ → ℝ, ∀ᶠ i in l, C (r i) * cost (r i) ≤ H i := by
  refine ⟨fun _ => 1, fun _ => zero_lt_one, ?_⟩
  intro C
  exact tendsto_atTop.1 hlim (C 1 * cost 1)

/-- Absorb an additive constant in the height of a rational function. -/
theorem absorb_height_constant (hlim : Tendsto H l atTop)
    {h : ι → ℝ} {degree error : ℝ}
    (hbound : ∀ᶠ i in l, h i ≤ degree * H i + error) :
    ∃ C : ℝ, ∀ᶠ i in l, h i ≤ C * H i := by
  refine ⟨degree + 1, ?_⟩
  filter_upwards [hbound, tendsto_atTop.1 hlim error] with i hi he
  rw [add_mul, one_mul]
  exact hi.trans (add_le_add le_rfl he)

/-- The elementary scalar step, isolated from the sums over places. -/
theorem height_le_twice_error {m height total error : ℝ}
    (hm : 0 < m) (hlower : height ≤ m * total + error)
    (hupper : total ≤ 1 / (2 * m) * height) :
    height ≤ 2 * error := by
  have hscaled := mul_le_mul_of_nonneg_left hupper hm.le
  rw [← mul_assoc, show m * (1 / (2 * m)) = (1 : ℝ) / 2 by
    field_simp <;> ring] at hscaled
  linarith only [hlower, hscaled]

/-- The upper bound holds for all choices on a single eventual set.
    The lower bound only requires one choice at each point. -/
theorem pluricanonical_contradiction [l.NeBot] {Selection : Type*}
    (hlim : Tendsto H l atTop) {m : ℝ} (hm : 0 < m)
    (total : ι → Selection → ℝ) (error : ℝ)
    (hlower : ∀ᶠ i in l, ∃ sel, H i ≤ m * total i sel + error)
    (hjac : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ sel, total i sel ≤ ε * H i) :
    False := by
  have hupper := hjac (1 / (2 * m)) (by positivity)
  obtain ⟨i, ⟨sel, hsel⟩, hu, hlarge⟩ :=
    (hlower.and (hupper.and (tendsto_atTop.1 hlim (2 * error + 1)))).exists
  have hsmall := height_le_twice_error hm hsel (hu sel)
  linarith only [hlarge, hsmall]

end Q473.Height
