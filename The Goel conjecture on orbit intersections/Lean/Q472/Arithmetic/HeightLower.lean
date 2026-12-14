import Q472.Arithmetic.FinitePlaces
import Q472.Arithmetic.Local

/-!
A certificate for a rational lower bound for the normalized height.
It is enough to find a finite nonunit or a complex embedding at which
the element or its inverse has modulus at least 1 + 1/D.
-/

namespace Q472.Arithmetic.HeightLower

open NumberField Q472.Height.NumberField

variable {K : Type*} [Field K] [NumberField K]

private theorem log_lower (D : ℕ) (hD : 0 < D) :
    1 / ((D : ℝ) + 1) ≤ Real.log (1 + 1 / (D : ℝ)) := by
  have hd : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  have h := Real.log_le_sub_one_of_pos (show 0 < (1 + 1 / (D : ℝ))⁻¹ by positivity)
  have hi : (1 + 1 / (D : ℝ))⁻¹ = 1 - 1 / ((D : ℝ) + 1) := by
    field_simp
    ring
  rw [Real.log_inv, hi] at h
  linarith

private theorem finite_le (x : Kˣ) (v : FinitePlace K) :
    Real.log (v (x : K)) / (Module.finrank ℚ K : ℝ) ≤ height x := by
  have h := Local.posLog_sum_le x ({v} : Finset (FinitePlace K))
    (FinitePlaces.standard K).place (FinitePlaces.standard K).inj
  rw [Finset.sum_singleton] at h
  have hl : Real.log (v (x : K)) ≤ Real.posLog (v (x : K)) := le_max_right 0 _
  exact (div_le_div_of_nonneg_right hl (Nat.cast_nonneg _)).trans h

private theorem infinite_le (x : Kˣ) (σ : K →+* ℂ) :
    Real.log ‖σ (x : K)‖ / (Module.finrank ℚ K : ℝ) ≤ height x := by
  rw [height, NumberField.logHeight₁_eq]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine le_trans ?_ (le_add_of_nonneg_right (finsum_nonneg fun _ => Real.posLog_nonneg))
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun v : InfinitePlace K => (v.mult : ℝ) * Real.posLog (v (x : K)))
    (fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)
    (Finset.mem_univ (InfinitePlace.mk σ)))
  have hm : 1 ≤ (InfinitePlace.mk σ).mult := InfinitePlace.mult_pos
  rw [InfinitePlace.apply]
  have hl : Real.log ‖σ (x : K)‖ ≤ Real.posLog ‖σ (x : K)‖ := le_max_right 0 _
  exact hl.trans (le_mul_of_one_le_left Real.posLog_nonneg (by exact_mod_cast hm))

theorem height_ge (x : Kˣ) (D w : ℕ) (hD : 0 < D) (hw : Module.finrank ℚ K ≤ w)
    (hx : (∃ v : NumberField.FinitePlace K, v (x : K) ≠ 1) ∨
      (∃ σ : K →+* ℂ, 1 + 1 / (D : ℝ) ≤ ‖σ (x : K)‖ ∨
        1 + 1 / (D : ℝ) ≤ ‖σ ((x : K)⁻¹)‖)) :
    1 / ((w * (D + 1) : ℕ) : ℝ) ≤ Q472.Height.NumberField.height x := by
  have hd : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  have hdeg : 0 < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have lower (a : ℝ) (ha : 1 + 1 / (D : ℝ) ≤ a) :
      1 / ((w * (D + 1) : ℕ) : ℝ) ≤ Real.log a / (Module.finrank ℚ K : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm (w : ℝ), ← div_div]
    refine (div_le_div_of_nonneg_left (by positivity) hdeg (Nat.cast_le.mpr hw)).trans ?_
    exact div_le_div_of_nonneg_right
      ((log_lower D hD).trans (Real.log_le_log (by positivity) ha)) hdeg.le
  rcases hx with ⟨v, hv⟩ | ⟨σ, hs | hs⟩
  · have hn : (2 : ℝ) ≤ FinitePlaces.norm v := by
      have hn' : 2 ≤ v.maximalIdeal.asIdeal.absNorm :=
        NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
      unfold FinitePlaces.norm
      exact_mod_cast hn'
    have h₁ : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hD
    have h₂ : 1 + 1 / (D : ℝ) ≤ FinitePlaces.norm v := by
      have := (div_le_iff₀ hd).mpr (show (1 : ℝ) ≤ 1 * (D : ℝ) by simpa using h₁)
      linarith
    refine (lower _ h₂).trans ?_
    rcases FinitePlaces.local_bound x v ((FinitePlaces.mem_support x v).mpr hv) with h | h
    · exact h.trans (finite_le x v)
    · rw [← height_inv x]
      have hv' := finite_le x⁻¹ v
      rw [Units.val_inv_eq_inv_val] at hv'
      exact h.trans hv'
  · exact (lower _ hs).trans (infinite_le x σ)
  · rw [← height_inv x]
    have hi := infinite_le x⁻¹ σ
    rw [Units.val_inv_eq_inv_val] at hi
    exact (lower _ hs).trans hi

end Q472.Arithmetic.HeightLower
