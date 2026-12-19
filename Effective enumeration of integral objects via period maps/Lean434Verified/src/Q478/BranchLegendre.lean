import Mathlib

namespace Q478.Branch

variable {K : Type*} [Field K]

def legendreJ (t : K) : K :=
  256 * (1 - t + t^2)^3 / (t^2 * (1-t)^2)

theorem legendreJ_descends (t : K) :
    legendreJ t = 256 * (1 - t*(1-t))^3 / (t*(1-t))^2 := by
  unfold legendreJ
  rw [mul_pow, show 1 - t*(1-t) = 1 - t + t^2 by ring]

theorem legendreJ_reflection (t : K) : legendreJ (1-t) = legendreJ t := by
  rw [legendreJ_descends, legendreJ_descends, sub_sub_cancel, mul_comm (1-t) t]

theorem legendreJ_inversion {t : K} (h : t ≠ 0) (h' : t ≠ 1) :
    legendreJ t⁻¹ = legendreJ t := by
  have a : 1 - t ≠ 0 := sub_ne_zero.mpr h'.symm
  have b : 1 - t⁻¹ ≠ 0 := sub_ne_zero.mpr (fun e => h' (inv_eq_one.mp e.symm))
  unfold legendreJ
  field_simp
  ring

theorem legendreJ_orbit [CharZero K] {t x : K}
    (ht : t ≠ 0) (ht' : t ≠ 1) (hx : x ≠ 0) (hx' : x ≠ 1)
    (e : legendreJ x = legendreJ t) :
    x ∈ ({t, 1-t, 1/t, 1/(1-t), t/(t-1), (t-1)/t} : Set K) := by
  have a := sub_ne_zero.mpr ht'.symm
  have b := sub_ne_zero.mpr hx'.symm
  unfold legendreJ at e
  have c := (div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hx) (pow_ne_zero 2 b))
    (mul_ne_zero (pow_ne_zero 2 ht) (pow_ne_zero 2 a))).mp e
  have d : (x-t)*(x-(1-t))*(x*t-1)*(x*(1-t)-1)*(x*(t-1)-t)*(x*t-(t-1)) = 0 := by
    linear_combination -1/256 * c
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, eq_div_iff ht,
    eq_div_iff a, eq_div_iff (sub_ne_zero.mpr ht')]
  simp only [mul_eq_zero, sub_eq_zero] at d
  tauto

theorem legendreJ_finite [CharZero K] (j : K) :
    {x : K | x ≠ 0 ∧ x ≠ 1 ∧ legendreJ x = j}.Finite := by
  by_cases h : ∃ t : K, t ≠ 0 ∧ t ≠ 1 ∧ legendreJ t = j
  · obtain ⟨t, ht, ht', e⟩ := h
    have f : ({t, 1-t, 1/t, 1/(1-t), t/(t-1), (t-1)/t} : Set K).Finite := by
      simp
    exact f.subset fun x hx => legendreJ_orbit ht ht' hx.1 hx.2.1 (hx.2.2.trans e.symm)
  · exact (Set.finite_empty : (∅ : Set K).Finite).subset fun x hx => (h ⟨x,hx⟩).elim

end Q478.Branch
