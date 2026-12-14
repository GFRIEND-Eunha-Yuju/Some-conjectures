import Mathlib

/-! Weighted truncation and collisions at one index. -/
namespace Q474.Counting

open Finset

variable {ι ν : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
/-- The exceptional contribution is nonnegative after combining the two bounds. -/
theorem exceptional (E : Finset ι) (c m H : ι → ℝ) (L : ℝ)
    (hc : ∀ i ∈ E, m i ≤ L * c i) (hh : ∀ i ∈ E, 0 ≤ H i) :
    0 ≤ (L - 1) * (∑ i ∈ E, c i * H i) +
      ∑ i ∈ E, (c i - m i) * H i := by
  rw [mul_sum, ← sum_add_distrib]
  refine sum_nonneg fun i hi => ?_
  calc
    0 ≤ (L * c i - m i) * H i := mul_nonneg (sub_nonneg.mpr (hc i hi)) (hh i hi)
    _ = _ := by ring

omit [DecidableEq ι] in
/-- The two counts use the same heights for the exceptional divisors. -/
theorem combine (E : Finset ι) (c m H : ι → ℝ)
    (L height radical logIndex auxiliary error constant₁ constant₂ : ℝ)
    (hL : 1 ≤ L) (hc : ∀ i ∈ E, m i ≤ L * c i) (hh : ∀ i ∈ E, 0 ≤ H i)
    (boundary : ∑ i ∈ E, c i * H i ≤ logIndex + error * auxiliary + constant₁)
    (total : height + ∑ i ∈ E, (c i - m i) * H i ≤
      radical + logIndex + error * auxiliary + constant₂) :
    height ≤ radical + L * logIndex + L * error * auxiliary +
      (L - 1) * constant₁ + constant₂ := by
  linarith only [total, exceptional E c m H L hc hh,
    mul_le_mul_of_nonneg_left boundary (sub_nonneg.mpr hL)]

/-- Multiplicity one in the union isolates one factor. -/
theorem unique_factor (I : Finset ι) (ord : ι → ℕ) (i : ι) (hi : i ∈ I)
    (hpos : 0 < ord i) (hone : ∑ j ∈ I, ord j = 1) :
    ord i = 1 ∧ ∀ j ∈ I, j ≠ i → ord j = 0 := by
  have he := add_sum_erase I ord hi
  have hz : ∑ j ∈ I.erase i, ord j = 0 := by omega
  refine ⟨by omega, fun j hj hji => ?_⟩
  have hb := single_le_sum (f := ord) (fun _ _ => Nat.zero_le _)
    (show j ∈ I.erase i from mem_erase.mpr ⟨hji,hj⟩)
  omega

/-- At an omitted place the whole mass is lost. At a counted place with
two or more contacts its mass is at most twice the loss. -/
theorem local_loss (I : Finset ι) (ord : ι → ℕ) (i : ι) (hi : i ∈ I)
    (weight : ℝ) (hw : 0 ≤ weight) (good : Bool) :
    (ord i : ℝ) * weight ≤
      (if good = true ∧ ord i = 1 ∧ ∀ j ∈ I, j ≠ i → ord j = 0 then weight else 0)
      + 2 * (((∑ j ∈ I, ord j : ℕ) : ℝ) * weight -
        (if good = true ∧ 0 < ∑ j ∈ I, ord j then weight else 0)) := by
  have bound : ord i ≤ ∑ j ∈ I, ord j :=
    single_le_sum (fun _ _ => Nat.zero_le _) hi
  have le : (ord i : ℝ) * weight ≤ ((∑ j ∈ I, ord j : ℕ) : ℝ) * weight :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast bound) hw
  have lower : 0 ≤ (ord i : ℝ) * weight := mul_nonneg (by positivity) hw
  split_ifs with h k k
  · have h' : (1 : ℝ) ≤ (↑(∑ j ∈ I, ord j) : ℝ) := by exact_mod_cast k.2
    rw [h.2.1, Nat.cast_one, one_mul]
    linarith only [mul_le_mul_of_nonneg_right h' hw]
  · linarith only [hw, lower, le]
  · by_cases hone : ∑ j ∈ I, ord j = 1
    · have hz : ord i = 0 := by
        by_contra hn
        exact h ⟨k.1,unique_factor I ord i hi (Nat.pos_of_ne_zero hn) hone⟩
      simp [hz, hone]
    · have htwo : 2 ≤ ∑ j ∈ I, ord j := by have := k.2; omega
      have h' : (2 : ℝ) ≤ (↑(∑ j ∈ I, ord j) : ℝ) := by exact_mod_cast htwo
      linarith only [le, mul_le_mul_of_nonneg_right h' hw]
  · linarith only [le, lower]

theorem isolated_mass (I : Finset ι) (V : Finset ν)
    (ord : ν → ι → ℕ) (weight : ν → ℝ) (good : ν → Bool)
    (hw : ∀ v ∈ V, 0 ≤ weight v) (i : ι) (hi : i ∈ I) :
    (∑ v ∈ V, (ord v i : ℝ) * weight v) ≤
      (∑ v ∈ V, if good v = true ∧ ord v i = 1 ∧
        ∀ j ∈ I, j ≠ i → ord v j = 0 then weight v else 0)
      + 2 * ((∑ v ∈ V, ((∑ j ∈ I, ord v j : ℕ) : ℝ) * weight v) -
        ∑ v ∈ V, if good v = true ∧ 0 < ∑ j ∈ I, ord v j then weight v else 0) := by
  rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun v hv => local_loss I (ord v) i hi (weight v) (hw v hv) (good v)

end Q474.Counting
