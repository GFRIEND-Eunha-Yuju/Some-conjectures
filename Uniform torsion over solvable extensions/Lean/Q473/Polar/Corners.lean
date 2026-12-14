import Mathlib

/-! Q473 §3.4. Right ideal isomorphisms determine corner rings.
An isomorphism of the complementary ideals is needed only for conjugacy. -/

namespace Q473.Polar

variable {R : Type*} [Ring R] {e f : R}

/-- For an idempotent e, the fixed subgroup of left multiplication is eR. -/
def fixedRightIdeal (e : R) : AddSubgroup R where
  carrier := {x | e * x = x}
  zero_mem' := mul_zero e
  add_mem' := by
    intro x y hx hy
    exact (mul_add e x y).trans (congrArg₂ (· + ·) hx hy)
  neg_mem' := by
    intro x hx
    exact (mul_neg e x).trans (congrArg Neg.neg hx)

theorem mem_fixedRightIdeal_iff (he : e * e = e) (x : R) :
    x ∈ fixedRightIdeal e ↔ ∃ r : R, e * r = x := by
  constructor
  · exact fun hx => ⟨x, hx⟩
  · rintro ⟨r, rfl⟩
    change e * (e * r) = e * r
    rw [← mul_assoc, he]

def fixedRightMul (x : ↥(fixedRightIdeal e)) (r : R) : ↥(fixedRightIdeal e) :=
  ⟨x.val * r, by
    change e * (x.val * r) = x.val * r
    rw [← mul_assoc, show e * x.val = x.val from x.property]⟩

/-- Additivity and compatibility with the right action, without passage to Rᵐᵒᵖ. -/
structure RightIdealIso (e f : R) where
  equiv : ↥(fixedRightIdeal e) ≃+ ↥(fixedRightIdeal f)
  right_mul : ∀ x r, equiv (fixedRightMul x r) = fixedRightMul (equiv x) r

def RightIdealIso.symm (F : RightIdealIso e f) : RightIdealIso f e where
  equiv := F.equiv.symm
  right_mul := by
    intro x r
    apply F.equiv.injective
    rw [F.right_mul, F.equiv.apply_symm_apply, F.equiv.apply_symm_apply]

theorem RightIdealIso.eval_mul (F : RightIdealIso e f) (he : e * e = e)
    (x : ↥(fixedRightIdeal e)) :
    (F.equiv ⟨e, he⟩).val * x.val = (F.equiv x).val := by
  have hx : fixedRightMul (e := e) ⟨e, he⟩ x.val = x := Subtype.ext x.property
  change (fixedRightMul (F.equiv ⟨e, he⟩) x.val).val = _
  rw [← F.right_mul, hx]

theorem RightIdealIso.factors (F : RightIdealIso e f) (he : e * e = e) (hf : f * f = f) :
    ∃ a b : R, f * a = a ∧ a * e = a ∧ e * b = b ∧ b * f = b ∧ a * b = f ∧ b * a = e := by
  refine ⟨(F.equiv ⟨e, he⟩).val, (F.equiv.symm ⟨f, hf⟩).val,
    (F.equiv ⟨e, he⟩).property, F.eval_mul he ⟨e, he⟩,
    (F.equiv.symm ⟨f, hf⟩).property, F.symm.eval_mul hf ⟨f, hf⟩, ?_, ?_⟩
  · rw [F.eval_mul he, F.equiv.apply_symm_apply]
  · exact (F.symm.eval_mul hf (F.equiv ⟨e, he⟩)).trans
      (congrArg Subtype.val (F.equiv.symm_apply_apply ⟨e, he⟩))

/-- The ambient unit need not belong to this subring. Its own identity is e. -/
def cornerRing (e : R) : NonUnitalSubring R where
  carrier := {x | e * x = x ∧ x * e = x}
  zero_mem' := ⟨mul_zero _, zero_mul _⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨(mul_add e x y).trans (congrArg₂ (· + ·) hx.1 hy.1),
      (add_mul x y e).trans (congrArg₂ (· + ·) hx.2 hy.2)⟩
  neg_mem' := by
    intro x hx
    exact ⟨(mul_neg e x).trans (congrArg Neg.neg hx.1),
      (neg_mul x e).trans (congrArg Neg.neg hx.2)⟩
  mul_mem' := by
    intro x y hx hy
    change e * (x * y) = x * y ∧ (x * y) * e = x * y
    exact ⟨by rw [← mul_assoc, hx.1], by rw [mul_assoc, hy.2]⟩

theorem mem_cornerRing_iff (he : e * e = e) (x : R) :
    x ∈ cornerRing e ↔ ∃ r : R, e * r * e = x := by
  constructor
  · intro hx
    change e * x = x ∧ x * e = x at hx
    exact ⟨x, by rw [hx.1, hx.2]⟩
  · rintro ⟨r, rfl⟩
    change e * (e * r * e) = e * r * e ∧ e * r * e * e = e * r * e
    exact ⟨by rw [← mul_assoc, ← mul_assoc, he], by rw [mul_assoc (e * r), he]⟩

/-- The corner is determined by a single right-ideal isomorphism.
The constructed ring equivalence takes the source identity to the target identity. -/
theorem RightIdealIso.corner_equiv (F : RightIdealIso e f) (he : e * e = e) (hf : f * f = f) :
    ∃ φ : ↥(cornerRing e) ≃+* ↥(cornerRing f), (φ ⟨e, he, he⟩).val = f := by
  obtain ⟨a, b, fa, ae, eb, bf, ab, ba⟩ := F.factors he hf
  let φ : ↥(cornerRing e) ≃+* ↥(cornerRing f) :=
    { toFun := fun x => ⟨a * x.val * b, by
        change f * (a * x.val * b) = a * x.val * b ∧ a * x.val * b * f = a * x.val * b
        exact ⟨by rw [← mul_assoc, ← mul_assoc, fa], by rw [mul_assoc (a * x.val), bf]⟩⟩
      invFun := fun y => ⟨b * y.val * a, by
        change e * (b * y.val * a) = b * y.val * a ∧ b * y.val * a * e = b * y.val * a
        exact ⟨by rw [← mul_assoc, ← mul_assoc, eb], by rw [mul_assoc (b * y.val), ae]⟩⟩
      left_inv := by
        intro x
        apply Subtype.ext
        have hx : e * x.val = x.val ∧ x.val * e = x.val := x.property
        change b * (a * x.val * b) * a = x.val
        rw [← mul_assoc b (a * x.val), ← mul_assoc b a, ba, hx.1, mul_assoc, ba, hx.2]
      right_inv := by
        intro y
        apply Subtype.ext
        have hy : f * y.val = y.val ∧ y.val * f = y.val := y.property
        change a * (b * y.val * a) * b = y.val
        rw [← mul_assoc a (b * y.val), ← mul_assoc a b, ab, hy.1, mul_assoc, ab, hy.2]
      map_add' := by
        intro x y
        apply Subtype.ext
        change a * (x.val + y.val) * b = a * x.val * b + a * y.val * b
        rw [mul_add, add_mul]
      map_mul' := by
        intro x y
        apply Subtype.ext
        have hy : e * y.val = y.val := y.property.1
        change a * (x.val * y.val) * b = a * x.val * b * (a * y.val * b)
        rw [← mul_assoc (a * x.val * b) (a * y.val), mul_assoc (a * x.val) b,
          ← mul_assoc b a, ba, hy, mul_assoc a x.val y.val] }
  refine ⟨φ, ?_⟩
  change a * e * b = f
  rw [ae, ab]

private theorem complementary_product {x y r : R} (hx : x * r = x)
    (hy : (1 - r) * y = y) : x * y = 0 := by
  have hz : x * (1 - r) = 0 := by rw [mul_sub, mul_one, hx, sub_self]
  calc
    x * y = x * ((1 - r) * y) := congrArg (x * ·) hy.symm
    _ = 0 := by rw [← mul_assoc, hz, zero_mul]

/-- With a second isomorphism of the complementary summands the
isomorphism is implemented by a unit of the ambient ring. -/
theorem RightIdealIso.exists_conjugating_unit (F : RightIdealIso e f)
    (H : RightIdealIso (1 - e) (1 - f)) (he : e * e = e) (hf : f * f = f) :
    ∃ u : Rˣ, (u : R) * e = f * (u : R) := by
  have hc : (1 - e) * (1 - e) = 1 - e := by rw [sub_mul, one_mul, mul_sub, mul_one, he,
    sub_self, sub_zero]
  have hd : (1 - f) * (1 - f) = 1 - f := by rw [sub_mul, one_mul, mul_sub, mul_one, hf,
    sub_self, sub_zero]
  obtain ⟨a, b, fa, ae, eb, bf, ab, ba⟩ := F.factors he hf
  obtain ⟨c, d, fc, ce, ed, df, cd, dc⟩ := H.factors hc hd
  have cb : c * b = 0 := complementary_product ce (by simpa using eb)
  have da : d * a = 0 := complementary_product df (by simpa using fa)
  have uv : (a + c) * (b + d) = 1 := by
    rw [add_mul, mul_add, mul_add, ab, cd, complementary_product ae ed, cb,
      add_zero, zero_add, add_comm, sub_add_cancel]
  have vu : (b + d) * (a + c) = 1 := by
    rw [add_mul, mul_add, mul_add, ba, dc, complementary_product bf fc, da,
      add_zero, zero_add, add_comm, sub_add_cancel]
  refine ⟨⟨a + c, b + d, uv, vu⟩, ?_⟩
  change (a + c) * e = f * (a + c)
  have c0 : c * e = 0 := complementary_product ce (by simpa using he)
  rw [add_mul, mul_add, ae, fa, c0, complementary_product hf fc]

end Q473.Polar
