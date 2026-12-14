import Mathlib

namespace Q475

/-- The heights of the standard generators bound the height on the full lattice. -/
theorem lattice_height_bound {d : ℕ} (h : (Fin d → ℤ) → ℝ)
    (hadd : ∀ a b, h (a + b) ≤ h a + h b)
    (hmul : ∀ (k : ℤ) a, h (k • a) = ‖k‖ * h a)
    {H : ℝ} (hH : 0 ≤ H) (he : ∀ i, h (Pi.single i 1) ≤ H)
    (a : Fin d → ℤ) : h a ≤ (d : ℝ) * H * ‖a‖ := by
  have expand : (∑ i : Fin d, a i • (Pi.single i 1 : Fin d → ℤ)) = a := by
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Ne.symm hij]
    · simp
  have bound (s : Finset (Fin d)) :
      h (∑ i ∈ s, a i • Pi.single i 1) ≤ (s.card : ℝ) * H * ‖a‖ := by
    induction s using Finset.induction_on with
    | empty =>
      have hzero : h 0 = 0 := by simpa using hmul 0 0
      simp [hzero]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      refine (hadd _ _).trans ?_
      rw [hmul]
      calc
        _ ≤ ‖a‖ * H + (s.card : ℝ) * H * ‖a‖ :=
          add_le_add ((mul_le_mul_of_nonneg_left (he i) (norm_nonneg (a i))).trans
            (mul_le_mul_of_nonneg_right (norm_le_pi_norm a i) hH)) ih
        _ = _ := by ring
  simpa only [expand, Finset.card_univ, Fintype.card_fin] using bound Finset.univ

end Q475
