import Mathlib
namespace ELV

theorem pyramid_params :
    ∃ a b s t : ℝ, 0 < a ∧ b < 0 ∧ 0 < s ∧ s < t ∧
    s ^ 2 = (5 - Real.sqrt 5) / 2 ∧ t ^ 2 = (5 + Real.sqrt 5) / 2 ∧
    s ^ 2 = 1 + a ^ 2 ∧ s ^ 2 = (1/100:ℝ)^2 + (a-b)^2 ∧
    (1+1/100:ℝ)^2 + b^2 < s^2 ∧ 1 < s := by
  let a := (Real.sqrt 5 - 1) / 2
  let h := Real.sqrt ((5 - Real.sqrt 5) / 2 - (1/100:ℝ)^2)
  let s := Real.sqrt ((5 - Real.sqrt 5) / 2)
  let t := Real.sqrt ((5 + Real.sqrt 5) / 2)
  have e := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have f := Real.sqrt_nonneg 5
  have lo : 223/100 < Real.sqrt 5 := by nlinarith
  have hi : Real.sqrt 5 < 224/100 := by nlinarith
  have eh : h^2 = (5 - Real.sqrt 5) / 2 - (1/100:ℝ)^2 :=
    Real.sq_sqrt (by linarith)
  have es : s^2 = (5 - Real.sqrt 5) / 2 := Real.sq_sqrt (by linarith)
  have et : t^2 = (5 + Real.sqrt 5) / 2 := Real.sq_sqrt (by linarith)
  have ha : 61/100 < a := by unfold a; linarith
  have ha' : a < 62/100 := by unfold a; linarith
  have hh : 1 < h := by nlinarith [show 0 ≤ h from Real.sqrt_nonneg _]
  have hh' : h < 118/100 := by nlinarith
  have hs : 1 < s := by nlinarith [show 0 ≤ s from Real.sqrt_nonneg _]
  refine ⟨a, a-h, s, t, by linarith, by linarith, by linarith,
    by nlinarith [show 0 ≤ t from Real.sqrt_nonneg _], es, et, ?_, ?_, ?_, hs⟩
  · unfold a; nlinarith
  · rw [sub_sub_cancel]; linarith
  · nlinarith [mul_pos (show 0 < 57/100 + (a-h) by linarith)
      (show 0 < 57/100 - (a-h) by linarith)]

end ELV
