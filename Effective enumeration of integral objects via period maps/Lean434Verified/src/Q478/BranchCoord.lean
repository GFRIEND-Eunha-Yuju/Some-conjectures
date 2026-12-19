import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace Q478.Branch

variable {K : Type*} [Field K]

/-- Coordinate identities for the surface in examples.tex. -/
theorem surfaceParam (t u : K) :
    ((u - 3) * (2 * t - 1)) ^ 2 =
        (u - 3) ^ 2 * (1 - 4 * (t * (1 - t))) ∧
    t ^ 2 - t + t * (1 - t) = 0 := by
  constructor <;> ring

theorem surfaceUnits {t s : K} (hs : s = t * (1 - t)) (h : s ≠ 0) :
    t ≠ 0 ∧ t - 1 ≠ 0 ∧ t⁻¹ = (1 - t) / s ∧ (t - 1)⁻¹ = -t / s := by
  have ht : t ≠ 0 := fun e => h (by rw [hs, e, zero_mul])
  have hu : t - 1 ≠ 0 := fun e => h (by rw [hs, sub_eq_zero.mp e, sub_self, mul_zero])
  refine ⟨ht, hu, ?_, ?_⟩
  · rw [eq_div_iff h, hs, ← mul_assoc, inv_mul_cancel₀ ht, one_mul]
  · rw [eq_div_iff h, show s = (t - 1) * (-t) by rw [hs]; ring,
      ← mul_assoc, inv_mul_cancel₀ hu, one_mul]

theorem surfaceChart {a b s : K} (hp : a ≠ 0 ∨ b ≠ 0)
    (he : b ^ 2 = a ^ 2 * (1 - 4 * s)) :
    a ≠ 0 ∧ (b / a) ^ 2 = 1 - 4 * s := by
  have ha : a ≠ 0 := by
    intro h
    have hb : b = 0 := by
      simpa [h] using he
    exact hp.elim (fun f => f h) (fun f => f hb)
  refine ⟨ha, ?_⟩
  rw [div_pow, div_eq_iff (pow_ne_zero 2 ha), he, mul_comm]

theorem surfaceChartInverse {w s : K} (h2 : (2 : K) ≠ 0)
    (hw : w ^ 2 = 1 - 4 * s) :
    (1 + w) / 2 * (1 - (1 + w) / 2) = s ∧
    2 * ((1 + w) / 2) - 1 = w := by
  constructor
  · have he : 2 * ((1 + w) / 2) = 1 + w := mul_div_cancel₀ _ h2
    apply mul_left_cancel₀ (mul_ne_zero h2 h2)
    calc
      _ = (2 * ((1 + w) / 2)) * (2 - 2 * ((1 + w) / 2)) := by ring
      _ = _ := by rw [he]; linear_combination -hw
  · rw [mul_div_cancel₀ _ h2]
    ring

theorem surfaceInverse {u z s : K} (h2 : (2 : K) ≠ 0) (hu : u ≠ 3)
    (hz : z ^ 2 = (u - 3) ^ 2 * (1 - 4 * s)) :
    ∃! t : K, t * (1 - t) = s ∧ (u - 3) * (2 * t - 1) = z := by
  have hn := sub_ne_zero.mpr hu
  obtain ⟨hs, hw⟩ := surfaceChartInverse h2 (surfaceChart (.inl hn) hz).2
  refine ⟨(1 + z / (u - 3)) / 2, ⟨hs, ?_⟩, ?_⟩
  · rw [hw, mul_div_cancel₀ _ hn]
  · intro t ht
    have he : 2 * t - 1 = z / (u - 3) := by
      rw [← ht.2, mul_div_cancel_left₀ _ hn]
    apply mul_left_cancel₀ h2
    linear_combination he - hw

/-- Once a point of the fibre is chosen, this gives a two-element cover. -/
theorem surfaceFibrePair {s t v : K} (ht : t * (1 - t) = s)
    (hv : v * (1 - v) = s) : v = t ∨ v = 1 - t := by
  have he : (v - t) * (v - (1 - t)) = 0 := by
    linear_combination ht - hv
  exact (mul_eq_zero.mp he).imp sub_eq_zero.mp sub_eq_zero.mp

end Q478.Branch
