import Mathlib

/-! A Weierstrass equation generating a nonrational function field is smooth.
We complete the square, translate the repeated root to zero and recover both
coordinates from the slope of the line through the singular point. -/

namespace Q476.CurveWeierstrassSmooth

open WeierstrassCurve

variable {K F : Type*} [Field K] [Field F]

private theorem repeatedRoot (W : WeierstrassCurve K) (h : W.Δ = 0) :
    ∃ r : K, W.c₄ = r ^ 2 ∧ W.c₆ = -(r ^ 3) := by
  have hc := W.c_relation
  rw [h, mul_zero, eq_comm, sub_eq_zero] at hc
  by_cases hz : W.c₄ = 0
  · rw [hz, zero_pow (by decide : 3 ≠ 0)] at hc
    have h6 : W.c₆ = 0 := by
      by_contra hn
      exact pow_ne_zero 2 hn hc.symm
    exact ⟨0, by simp [hz], by simp [h6]⟩
  · have h2 : (-W.c₆ / W.c₄) ^ 2 = W.c₄ := by
      rw [div_pow, neg_sq, ← hc, div_eq_iff (pow_ne_zero 2 hz)]
      ring
    refine ⟨-W.c₆ / W.c₄, h2.symm, ?_⟩
    rw [show (-W.c₆ / W.c₄) ^ 3 = (-W.c₆ / W.c₄) ^ 2 * (-W.c₆ / W.c₄)
        by ring, h2]
    field_simp
    <;> ring

private theorem completedSquare (W : WeierstrassCurve F) {x y : F}
    (h : W.toAffine.Equation x y) :
    432 * (2 * y + W.a₁ * x + W.a₃) ^ 2 =
      (12 * x + W.b₂) ^ 3 - 3 * W.c₄ * (12 * x + W.b₂) - 2 * W.c₆ := by
  rw [Affine.equation_iff] at h
  simp only [c₄, c₆, b₂, b₄, b₆]
  linear_combination 1728 * h

variable [Algebra K F]

private theorem slope (r : K) (X Y : F)
    (h : 432 * Y ^ 2 =
      (X - algebraMap K F r) ^ 2 * (X + 2 * algebraMap K F r)) :
    ∃ t : F, X ∈ IntermediateField.adjoin K ({t} : Set F) ∧
      Y ∈ IntermediateField.adjoin K ({t} : Set F) := by
  by_cases he : X = algebraMap K F r
  · refine ⟨Y, ?_, IntermediateField.mem_adjoin_simple_self K Y⟩
    rw [he]
    exact IntermediateField.algebraMap_mem _ _
  let t := Y / (X - algebraMap K F r)
  let S := IntermediateField.adjoin K ({t} : Set F)
  have ht : t ∈ S := IntermediateField.mem_adjoin_simple_self K t
  have hr : algebraMap K F r ∈ S := S.algebraMap_mem r
  have hy : t * (X - algebraMap K F r) = Y := div_mul_cancel₀ _ (sub_ne_zero.mpr he)
  have hx : X = 432 * (t * t) - 2 * algebraMap K F r := by
    apply mul_right_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr he))
    rw [← hy] at h
    linear_combination -h
  have hxS : X ∈ S := by
    have h432 : (432 : F) ∈ S := by simpa using S.natCast_mem 432
    have h2 : (2 : F) ∈ S := by simpa using S.natCast_mem 2
    exact hx.symm ▸ S.sub_mem (S.mul_mem h432 (S.mul_mem ht ht)) (S.mul_mem h2 hr)
  refine ⟨t, hxS, ?_⟩
  exact hy ▸ S.mul_mem ht (S.sub_mem hxS hr)

/-- A singular Weierstrass equation forces its two generating functions
to lie in a single simple subextension. -/
theorem simple_of_discriminant_zero [CharZero K] (W : WeierstrassCurve K) {x y : F}
    (h : (W.baseChange F).toAffine.Equation x y) (hΔ : W.Δ = 0) :
    ∃ t : F, IntermediateField.adjoin K ({x, y} : Set F) ≤
      IntermediateField.adjoin K ({t} : Set F) := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨r, h4, h6⟩ := repeatedRoot W hΔ
  have hsq := completedSquare (W.baseChange F) h
  rw [baseChange, map_b₂, map_c₄, map_c₆, map_a₁, map_a₃, h4, h6,
    map_neg, map_pow, map_pow] at hsq
  obtain ⟨t, hX, hY⟩ := slope r (12 * x + algebraMap K F W.b₂)
    (2 * y + algebraMap K F W.a₁ * x + algebraMap K F W.a₃) (by rw [hsq]; ring)
  let S := IntermediateField.adjoin K ({t} : Set F)
  have h12 : (12 : F) ∈ S := by simpa using S.natCast_mem 12
  have h2 : (2 : F) ∈ S := by simpa using S.natCast_mem 2
  have hx : x ∈ S := by
    have hm := S.div_mem (S.sub_mem hX (S.algebraMap_mem W.b₂)) h12
    rwa [add_sub_cancel_right, mul_div_cancel_left₀ _ (by norm_num : (12 : F) ≠ 0)] at hm
  have hy : y ∈ S := by
    have hm := S.div_mem (S.sub_mem (S.sub_mem hY (S.algebraMap_mem W.a₃))
      (S.mul_mem (S.algebraMap_mem W.a₁) hx)) h2
    rwa [add_sub_cancel_right, add_sub_cancel_right,
      mul_div_cancel_left₀ _ (by norm_num : (2 : F) ≠ 0)] at hm
  refine ⟨t, IntermediateField.adjoin_le_iff.mpr ?_⟩
  intro z hz
  rcases Set.mem_insert_iff.mp hz with rfl | hz
  · exact hx
  · rw [Set.mem_singleton_iff.mp hz]
    exact hy

theorem isElliptic [CharZero K] (W : WeierstrassCurve K) {x y : F}
    (h : (W.baseChange F).toAffine.Equation x y)
    (gen : IntermediateField.adjoin K ({x, y} : Set F) = ⊤)
    (nonrat : ∀ t : F, IntermediateField.adjoin K ({t} : Set F) ≠ ⊤) :
    W.IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  intro hΔ
  obtain ⟨t, ht⟩ := simple_of_discriminant_zero W h hΔ
  rw [gen] at ht
  exact nonrat t (top_unique ht)

end Q476.CurveWeierstrassSmooth
