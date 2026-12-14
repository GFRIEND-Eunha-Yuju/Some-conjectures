import Q476.AlgoNormalHeight
import Q476.GeomPointwise
import Q476.GeomAssembly

namespace Q476.Algo

theorem certificate_error_bound (D A m : ℕ) (hA : 0 < A) (hm : 0 < m) :
    (D : ℝ) * (Real.log A / m) ≤ ((D * A : ℕ) : ℝ) := by
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast (show 1 ≤ A from hA)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
  rw [Nat.cast_mul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg D)
  exact (div_le_self (Real.log_nonneg hA') hm').trans
    ((Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hA')).trans (sub_le_self _ zero_le_one))

variable {K : Type*} [Field K] [NumberField K] {d : ℕ}

/-- The recurrence only tests the starting point of the triple. -/
theorem recurrence_of_witness (x : ℕ → NormalPoint K d)
    (exceptional : NormalPoint K d → Bool) (b A m : ℕ) (hA : 0 < A) (hm : 0 < m)
    (w : ∀ i : ℕ, ¬ (exceptional (x i) = true) →
      GeomPointwise.Witness ![(x i).val, (x (i + 2)).val] (x (i + 1)).val
        ![b, 1] m (4*b + 2) (A : ℝ)) :
    ∀ i : ℕ, ¬ (exceptional (x i) = true) →
      (4 * (b : ℝ) + 2) * normalHeight (x (i + 1)) - Real.log A / m ≤
        normalHeight (x (i + 2)) + b * normalHeight (x i) := by
  intro i hi
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast (show 1 ≤ A from hA)
  rw [sub_le_iff_le_add, add_comm (normalHeight (x (i + 2))) ((b : ℝ) * normalHeight (x i))]
  exact GeomPointwise.triple hm hA' (normalPoint_ne_zero (x i))
    (normalPoint_ne_zero (x (i + 1))) (normalPoint_ne_zero (x (i + 2))) (w i hi)

/-- Use the same length and slope for the growth gap and the return estimate. -/
theorem endpoint_of_witness (x : ℕ → NormalPoint K d)
    (exceptional : NormalPoint K d → Bool) (b degree A m : ℕ)
    (hb : 1 ≤ b) (hA : 0 < A) (hm : 0 < m)
    (w : ∀ i : ℕ, exceptional (x (i + (degree + 1))) = true →
      GeomPointwise.Witness ![(x i).val] (x (i + (degree + 1))).val
        ![b ^ (degree + 1) * degree + 1] m 1 (A : ℝ)) :
    ((b ^ (degree + 1) * degree + 1 : ℕ) : ℝ) + 1 ≤ (2 * (b : ℝ)) ^ (degree + 1) ∧
    ∀ i : ℕ, exceptional (x (i + (degree + 1))) = true →
      normalHeight (x (i + (degree + 1))) ≤
        ((b ^ (degree + 1) * degree + 1 : ℕ) : ℝ) * normalHeight (x i) + Real.log A / m := by
  refine ⟨GeomAssembly.explicit_growth_gap b degree hb, ?_⟩
  intro i hi
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast (show 1 ≤ A from hA)
  exact GeomPointwise.pair hm hA' (normalPoint_ne_zero (x i))
    (normalPoint_ne_zero (x (i + (degree + 1)))) (w i hi)

end Q476.Algo
