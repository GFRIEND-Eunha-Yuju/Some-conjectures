import Mathlib

/-! # Location of the roots in the four example polynomials -/

namespace Q411

theorem cubic_roots (x : ℝ) :
    x ^ 3 - 9 / 11 * x = 0 ↔
      x = 0 ∨ x = 3 / Real.sqrt 11 ∨ x = -(3 / Real.sqrt 11) := by
  have h : ((3 : ℝ) / Real.sqrt 11) ^ 2 = 9 / 11 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11)]
    norm_num
  have hf : x ^ 3 - 9 / 11 * x =
      x * ((x - 3 / Real.sqrt 11) * (x - -(3 / Real.sqrt 11))) := by
    rw [← h]
    ring
  rw [hf, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]

theorem cubic_inside {x : ℝ} (h : x ^ 3 - 9 / 11 * x = 0) : |x| < 1 := by
  have hf : x * (x ^ 2 - 9 / 11) = 0 := by linarith
  rcases mul_eq_zero.mp hf with hx | hx
  · simp [hx]
  · apply abs_lt.mpr
    constructor <;> nlinarith

private theorem four_roots (p q r s : ℝ) (hr : 1 ≤ r) (hrs : r < s)
    (h₀ : 0 < q) (h₁ : 1 - p + q < 0)
    (h₂ : r ^ 2 - p * r + q < 0) (h₃ : 0 < s ^ 2 - p * s + q) :
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 1 < b ∧ r < b ^ 2 ∧ b ^ 2 < s ∧
      ∀ x : ℝ, x ^ 4 - p * x ^ 2 + q = 0 ↔
        x = a ∨ x = -a ∨ x = b ∨ x = -b := by
  let f : ℝ → ℝ := fun t => t ^ 2 - p * t + q
  have hc : Continuous f := by unfold f; fun_prop
  have e₀ : 0 < f 0 := by simpa [f] using h₀
  have e₁ : f 1 < 0 := by simpa [f] using h₁
  obtain ⟨u, hu, eu⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num)
    hc.continuousOn (show (0 : ℝ) ∈ Set.Icc (f 1) (f 0) from ⟨e₁.le, e₀.le⟩)
  obtain ⟨v, hv, ev⟩ := intermediate_value_Icc hrs.le hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f r) (f s) from ⟨h₂.le, h₃.le⟩)
  have hu₀ : 0 < u := hu.1.lt_of_ne fun h => (ne_of_gt e₀) (h.symm ▸ eu)
  have hu₁ : u < 1 := hu.2.lt_of_ne fun h => (ne_of_lt e₁) (h ▸ eu)
  have hv₀ : r < v := hv.1.lt_of_ne fun h =>
    (ne_of_lt (show f r < 0 from h₂)) (h.symm ▸ ev)
  have hv₁ : v < s := hv.2.lt_of_ne fun h =>
    (ne_of_gt (show 0 < f s from h₃)) (h ▸ ev)
  have hv₂ : 1 < v := hr.trans_lt hv₀
  have hu' := Real.sq_sqrt hu₀.le
  have hv' := Real.sq_sqrt (show 0 ≤ v by linarith)
  have ha := Real.sqrt_pos.2 hu₀
  have hb := Real.sqrt_nonneg v
  refine ⟨Real.sqrt u, Real.sqrt v, ha, by nlinarith, by nlinarith, by rwa [hv'],
    by rwa [hv'], ?_⟩
  change u ^ 2 - p * u + q = 0 at eu
  change v ^ 2 - p * v + q = 0 at ev
  have hz : (u - v) * (u + v - p) = 0 := by linarith
  have ep := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
    (sub_ne_zero.mpr (ne_of_lt (hu₁.trans hv₂))))
  have eq : q = u * v := by rw [← ep] at eu; linarith
  intro x
  have hf : x ^ 4 - p * x ^ 2 + q =
      ((x - Real.sqrt u) * (x - -Real.sqrt u)) *
      ((x - Real.sqrt v) * (x - -Real.sqrt v)) := by
    calc
      _ = (x ^ 2 - u) * (x ^ 2 - v) := by rw [← ep, eq]; ring
      _ = _ := by
        conv_lhs => rw [← hu', ← hv']
        ring
  simp only [hf, mul_eq_zero, sub_eq_zero, or_assoc]

theorem quartic_roots :
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 1 < b ∧ b ^ 2 < 25 / 23 ∧
      ∀ x : ℝ, x ^ 4 - 270 / 175 * x ^ 2 + 87 / 175 = 0 ↔
        x = a ∨ x = -a ∨ x = b ∨ x = -b := by
  obtain ⟨a, b, ha, ha', hb, _, hs, h⟩ :=
    four_roots (270 / 175) (87 / 175) 1 (25 / 23)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨a, b, ha, ha', hb, hs, h⟩

theorem quintic_roots :
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 1 < b ∧ 25 / 23 < b ^ 2 ∧
      ∀ x : ℝ, x ^ 5 - 65870 / 34839 * x ^ 3 + 30375 / 34839 * x = 0 ↔
        x = a ∨ x = -a ∨ x = b ∨ x = -b ∨ x = 0 := by
  obtain ⟨a, b, ha, ha', hb, hr, _, h⟩ :=
    four_roots (65870 / 34839) (30375 / 34839) (25 / 23) 2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨a, b, ha, ha', hb, hr, ?_⟩
  intro x
  have hf : x ^ 5 - 65870 / 34839 * x ^ 3 + 30375 / 34839 * x =
      (x ^ 4 - 65870 / 34839 * x ^ 2 + 30375 / 34839) * x := by ring
  simp only [hf, mul_eq_zero, h, or_assoc]

theorem quartic_outer :
    ∃! x : ℝ, 1 ≤ x ∧ x ^ 4 - 270 / 175 * x ^ 2 + 87 / 175 = 0 := by
  obtain ⟨a, b, ha, ha', hb, _, h⟩ := quartic_roots
  refine ⟨b, ⟨hb.le, (h b).mpr (by simp)⟩, ?_⟩
  rintro x ⟨hx, hfx⟩
  rcases (h x).mp hfx with h | h | h | h <;> linarith

theorem quintic_outer :
    ∃! x : ℝ, 1 ≤ x ∧ x ^ 5 - 65870 / 34839 * x ^ 3 + 30375 / 34839 * x = 0 := by
  obtain ⟨a, b, ha, ha', hb, _, h⟩ := quintic_roots
  refine ⟨b, ⟨hb.le, (h b).mpr (by simp)⟩, ?_⟩
  rintro x ⟨hx, hfx⟩
  rcases (h x).mp hfx with h | h | h | h | h <;> linarith

theorem outer_lt {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (fx : x ^ 4 - 270 / 175 * x ^ 2 + 87 / 175 = 0)
    (fy : y ^ 5 - 65870 / 34839 * y ^ 3 + 30375 / 34839 * y = 0) : x < y := by
  obtain ⟨a, b, _, _, hb, hs, h⟩ := quartic_roots
  obtain ⟨c, d, _, _, hd, ht, g⟩ := quintic_roots
  have ex : x = b := quartic_outer.unique ⟨hx, fx⟩ ⟨hb.le, (h b).mpr (by simp)⟩
  have ey : y = d := quintic_outer.unique ⟨hy, fy⟩ ⟨hd.le, (g d).mpr (by simp)⟩
  rw [ex, ey]
  nlinarith only [hb, hd, hs, ht]

theorem second_cubic_roots (x : ℝ) :
    x ^ 3 - 135 / 133 * x = 0 ↔
      x = 0 ∨ x = Real.sqrt (135 / 133) ∨ x = -Real.sqrt (135 / 133) := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 135 / 133 by norm_num)
  have hf : x ^ 3 - 135 / 133 * x =
      x * ((x - Real.sqrt (135 / 133)) * (x - -Real.sqrt (135 / 133))) := by
    conv_lhs => rw [← h]
    ring
  rw [hf, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]

theorem second_cubic_gt : 1 < Real.sqrt (135 / 133) := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 135 / 133 by norm_num)
  nlinarith [Real.sqrt_nonneg (135 / 133)]

end Q411
