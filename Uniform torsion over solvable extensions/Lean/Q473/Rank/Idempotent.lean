import Mathlib

/-!
The integral idempotent argument used in Sections 3 and 4 of Q473.
The scalar ring of a right module is the opposite ring.
-/

namespace Q473.Rank

variable {R : Type*} [Ring R]

/-- For an idempotent `e`, the right ideal `eR` presented as the fixed points
of left multiplication by `e`. -/
def idempotentRightIdeal (e : R) : Submodule Rᵐᵒᵖ R where
  carrier := {x | e * x = x}
  zero_mem' := mul_zero e
  add_mem' := by
    intro x y hx hy
    change e * (x + y) = x + y
    rw [mul_add, show e * x = x from hx, show e * y = y from hy]
  smul_mem' := by
    intro r x hx
    change e * (x * MulOpposite.unop r) = x * MulOpposite.unop r
    rw [← mul_assoc, show e * x = x from hx]

theorem mem_idempotentRightIdeal_iff {e x : R} (he : e * e = e) :
    x ∈ idempotentRightIdeal e ↔ ∃ r : R, e * r = x := by
  change e * x = x ↔ _
  constructor
  · exact fun h => ⟨x, h⟩
  · rintro ⟨r, rfl⟩
    rw [← mul_assoc, he]

private theorem rightIdeal_apply {e f : R} (he : e * e = e)
    (φ : idempotentRightIdeal e ≃ₗ[Rᵐᵒᵖ] idempotentRightIdeal f)
    (x : idempotentRightIdeal e) :
    (φ ⟨e, he⟩).val * x.val = (φ x).val := by
  have hx : MulOpposite.op x.val • (⟨e, he⟩ : idempotentRightIdeal e) = x := by
    apply Subtype.ext
    exact x.property
  have h := φ.map_smul (MulOpposite.op x.val) (⟨e, he⟩ : idempotentRightIdeal e)
  rw [hx] at h
  exact congrArg Subtype.val h.symm

/-- An isomorphism of the two right ideals yields inverse maps on the two
summands, represented by left multiplication by elements of opposite corners. -/
theorem corners_of_rightIdeal_equiv {e f : R} (he : e * e = e) (hf : f * f = f)
    (φ : idempotentRightIdeal e ≃ₗ[Rᵐᵒᵖ] idempotentRightIdeal f) :
    ∃ x y : R, x * e = x ∧ f * x = x ∧ y * f = y ∧ e * y = y ∧
      x * y = f ∧ y * x = e := by
  refine ⟨(φ ⟨e, he⟩).val, (φ.symm ⟨f, hf⟩).val, ?_, (φ ⟨e, he⟩).property,
    ?_, (φ.symm ⟨f, hf⟩).property, ?_, ?_⟩
  · exact rightIdeal_apply he φ ⟨e, he⟩
  · exact rightIdeal_apply hf φ.symm ⟨f, hf⟩
  · rw [rightIdeal_apply he φ (φ.symm ⟨f, hf⟩), φ.apply_symm_apply]
  · rw [rightIdeal_apply hf φ.symm (φ ⟨e, he⟩), φ.symm_apply_apply]

private theorem complementary_corner_product {a b c d e f : R}
    (ha : a * e = a) (hb : b * (1 - e) = b)
    (hc : e * c = c) (hd : (1 - e) * d = d)
    (hac : a * c = f) (hbd : b * d = 1 - f) :
    (a + b) * (c + d) = 1 := by
  have had : a * d = 0 := by
    calc
      a * d = a * ((1 - e) * d) := by rw [hd]
      _ = 0 := by rw [← mul_assoc, mul_sub, mul_one, ha, sub_self, zero_mul]
  have hbc : b * c = 0 := by
    calc
      b * c = b * (1 - e) * c := by rw [hb]
      _ = 0 := by rw [mul_assoc, sub_mul, one_mul, hc, sub_self, mul_zero]
  rw [add_mul, mul_add, mul_add, hac, had, hbc, hbd, add_zero, zero_add,
    add_comm, sub_add_cancel]

private theorem complementary_idempotent {e : R} (he : e * e = e) :
    (1 - e) * (1 - e) = 1 - e := by
  rw [mul_sub, mul_one, sub_mul, one_mul, he, sub_self, sub_zero]

/-- Matching the right ideals for both idempotents and their complements
is sufficient for conjugacy by a unit of the original integral ring. -/
theorem unit_conjugate_of_rightIdeal_equivs {e f : R} (he : e * e = e) (hf : f * f = f)
    (φ : idempotentRightIdeal e ≃ₗ[Rᵐᵒᵖ] idempotentRightIdeal f)
    (ψ : idempotentRightIdeal (1 - e) ≃ₗ[Rᵐᵒᵖ] idempotentRightIdeal (1 - f)) :
    ∃ u : Rˣ, (u : R) * e * (↑(u⁻¹) : R) = f := by
  obtain ⟨x, y, hxe, hfx, hyf, hey, hxy, hyx⟩ := corners_of_rightIdeal_equiv he hf φ
  obtain ⟨z, w, hze, hfz, hwf, hew, hzw, hwz⟩ :=
    corners_of_rightIdeal_equiv (complementary_idempotent he) (complementary_idempotent hf) ψ
  have huv := complementary_corner_product hxe hze hey hew hxy hzw
  have hvu := complementary_corner_product hyf hwf hfx hfz hyx hwz
  refine ⟨⟨x + z, y + w, huv, hvu⟩, ?_⟩
  change (x + z) * e * (y + w) = f
  have hze0 : z * e = 0 := by
    rw [mul_sub, mul_one] at hze
    exact sub_eq_self.mp hze
  have hfz0 : f * z = 0 := by
    rw [sub_mul, one_mul] at hfz
    exact sub_eq_self.mp hfz
  have hcomm : (x + z) * e = f * (x + z) := by
    rw [add_mul, mul_add, hxe, hze0, hfx, hfz0]
  rw [hcomm, mul_assoc, huv, mul_one]

end Q473.Rank
