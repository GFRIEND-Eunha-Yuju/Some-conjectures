import Base408

namespace Q408

-- Evaluate the sandwich at (r,r) to avoid expanding either inverse.
theorem corner (r : ℕ) (a : ℤ → ℚ) (h : Initial r a) (hu : IsUnit (T r a 0).det) (n : ℤ) :
    ((T r a 0)⁻¹ * T r a (-n) * (T r a 0)⁻¹) (Fin.last _) (Fin.last _) =
      (-1 : ℚ)^(r+2) * a (-n) := by
  let i : Fin (2*r+1+1) := ⟨r, by omega⟩
  let l := Fin.last (2*r+1)
  let B := (T r a 0)⁻¹ * T r a (-n) * (T r a 0)⁻¹
  have sand : T r a 0 * B * T r a 0 = T r a (-n) := by
    dsimp only [B]
    rw [← mul_assoc, ← mul_assoc, Matrix.mul_nonsing_inv _ hu, one_mul,
      mul_assoc, Matrix.nonsing_inv_mul _ hu, mul_one]
  have entry : (T r a 0 * B * T r a 0) i i = (-1 : ℚ)^(r+2) * B l l := by
    rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
    · have hl : T r a 0 l i = 1 := by
        change a (0 + ((2*r+1 : ℕ) : ℤ) - (r : ℤ)) = 1
        convert h.2.1 using 2 <;> omega
      rw [hl, mul_one, Matrix.mul_apply, Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
      · have hi : T r a 0 i l = (-1 : ℚ)^(r+2) := by
          change a (0 + (r : ℤ) - ((2*r+1 : ℕ) : ℤ)) = _
          convert h.2.2 using 2 <;> omega
        rw [hi]
      · intro j _ hj
        have hj' : j.val ≠ 2*r+1 := fun e => hj (Fin.ext e)
        have hz : T r a 0 i j = 0 := by
          change a (0 + (r : ℤ) - (j.val : ℤ)) = 0
          apply h.1 <;> omega
        rw [hz, zero_mul]
    · intro j _ hj
      have hj' : j.val ≠ 2*r+1 := fun e => hj (Fin.ext e)
      have hz : T r a 0 j i = 0 := by
        change a (0 + (j.val : ℤ) - (r : ℤ)) = 0
        apply h.1 <;> omega
      rw [hz, mul_zero]
  rw [sand] at entry
  change a (-n + (r : ℤ) - r) = _ at entry
  rw [add_sub_cancel_right] at entry
  change B l l = _
  rw [entry, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

end Q408
