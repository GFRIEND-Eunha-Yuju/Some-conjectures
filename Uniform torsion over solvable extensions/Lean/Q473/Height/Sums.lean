import Mathlib

/-! Finite-place bookkeeping for the weighted height comparison in §2.
The place type is arbitrary. The finite sets used for the coordinates and
the selected local Jacobians may depend on the point. -/

namespace Q473.Height

variable {V : Type*}

/-- A fixed effective error bounds its contribution on every finite set. -/
theorem weighted_error_le (S B : Finset V) (w E : V → ℝ)
    (hw : ∀ v, 0 ≤ w v) (hE : ∀ v, 0 ≤ E v)
    (hoff : ∀ v, v ∉ B → E v = 0) :
    (∑ v ∈ S, w v * E v) ≤ ∑ v ∈ B, w v * E v := by
  classical
  calc
    (∑ v ∈ S, w v * E v) = ∑ v ∈ S ∩ B, w v * E v := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro v hv hv'
      have hvB : v ∉ B := fun h => hv' (Finset.mem_inter.mpr ⟨hv, h⟩)
      rw [hoff v hvB, mul_zero]
    _ ≤ ∑ v ∈ B, w v * E v :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun v _ _ => mul_nonneg (hw v) (hE v))

/-- Sum the local estimates. In the height application, J includes the
subtracted penalty and E includes its fixed bad-place allowance. -/
theorem weighted_sum_le (S B : Finset V) (w G J E : V → ℝ) (m : ℝ)
    (hw : ∀ v, 0 ≤ w v) (hE : ∀ v, 0 ≤ E v)
    (hoff : ∀ v, v ∉ B → E v = 0)
    (hlocal : ∀ v ∈ S, G v ≤ m * J v + E v) :
    (∑ v ∈ S, w v * G v) ≤
      m * (∑ v ∈ S, w v * J v) + ∑ v ∈ B, w v * E v := by
  calc
    (∑ v ∈ S, w v * G v) ≤ ∑ v ∈ S, (m * (w v * J v) + w v * E v) := by
      apply Finset.sum_le_sum
      intro v hv
      rw [mul_left_comm m (w v), ← mul_add]
      exact mul_le_mul_of_nonneg_left (hlocal v hv) (hw v)
    _ = m * (∑ v ∈ S, w v * J v) + ∑ v ∈ S, w v * E v := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := add_le_add le_rfl (weighted_error_le S B w E hw hE hoff)

/-- Restrict a weighted global sum to any finite set containing the support
of the unweighted local values. -/
theorem weighted_finsum_eq_sum (S : Finset V) (w F : V → ℝ)
    (hoff : ∀ v, v ∉ S → F v = 0) :
    (∑ᶠ v, w v * F v) = ∑ v ∈ S, w v * F v := by
  classical
  apply finsum_eq_sum_of_support_subset
  intro v hv
  change w v * F v ≠ 0 at hv
  change v ∈ S
  by_contra h
  exact hv (by rw [hoff v h, mul_zero])

/-- The application only needs local estimates on a common finite support.
The exceptional set B need not be contained in this support. -/
theorem weighted_finsum_le (S B : Finset V) (w G J E : V → ℝ) (m : ℝ)
    (hw : ∀ v, 0 ≤ w v) (hE : ∀ v, 0 ≤ E v)
    (hoff : ∀ v, v ∉ B → E v = 0)
    (hG : ∀ v, v ∉ S → G v = 0) (hJ : ∀ v, v ∉ S → J v = 0)
    (hlocal : ∀ v ∈ S, G v ≤ m * J v + E v) :
    (∑ᶠ v, w v * G v) ≤
      m * (∑ᶠ v, w v * J v) + ∑ v ∈ B, w v * E v := by
  rw [weighted_finsum_eq_sum S w G hG, weighted_finsum_eq_sum S w J hJ]
  exact weighted_sum_le S B w G J E m hw hE hoff hlocal

/-- The logarithmic product formula cancels a common coordinate scale. -/
theorem weighted_sum_scale (S : Finset V) (w G X L : V → ℝ)
    (hscale : ∀ v ∈ S, G v = L v + X v)
    (hproduct : (∑ v ∈ S, w v * L v) = 0) :
    (∑ v ∈ S, w v * G v) = ∑ v ∈ S, w v * X v := by
  calc
    (∑ v ∈ S, w v * G v) = ∑ v ∈ S, (w v * L v + w v * X v) := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [hscale v hv, mul_add]
    _ = _ := by rw [Finset.sum_add_distrib, hproduct, zero_add]

/-- Two coordinate systems for the same point can use different finite
supports. The scale is automatically supported on their union. -/
theorem weighted_sum_scale_change_set (S T : Finset V) (w G X L : V → ℝ)
    (hG : ∀ v, v ∉ S → G v = 0) (hX : ∀ v, v ∉ T → X v = 0)
    (hscale : ∀ v, G v = L v + X v)
    (hproduct : (∑ᶠ v, w v * L v) = 0) :
    (∑ v ∈ S, w v * G v) = ∑ v ∈ T, w v * X v := by
  classical
  have hL : ∀ v, v ∉ S ∪ T → L v = 0 := by
    intro v hv
    have hs := hscale v
    rw [hG v (fun h => hv (Finset.mem_union.mpr (.inl h))),
        hX v (fun h => hv (Finset.mem_union.mpr (.inr h))), add_zero] at hs
    exact hs.symm
  rw [weighted_finsum_eq_sum (S ∪ T) w L hL] at hproduct
  calc
    (∑ v ∈ S, w v * G v) = ∑ v ∈ S ∪ T, w v * G v := by
      apply Finset.sum_subset Finset.subset_union_left
      intro v _ hv
      rw [hG v hv, mul_zero]
    _ = ∑ v ∈ S ∪ T, w v * X v :=
      weighted_sum_scale (S ∪ T) w G X L (fun v _ => hscale v) hproduct
    _ = ∑ v ∈ T, w v * X v := by
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro v _ hv
      rw [hX v hv, mul_zero]

theorem weighted_finsum_scale (S T : Finset V) (w G X L : V → ℝ)
    (hG : ∀ v, v ∉ S → G v = 0) (hX : ∀ v, v ∉ T → X v = 0)
    (hscale : ∀ v, G v = L v + X v)
    (hproduct : (∑ᶠ v, w v * L v) = 0) :
    (∑ᶠ v, w v * G v) = ∑ᶠ v, w v * X v := by
  rw [weighted_finsum_eq_sum S w G hG, weighted_finsum_eq_sum T w X hX]
  exact weighted_sum_scale_change_set S T w G X L hG hX hscale hproduct

end Q473.Height
