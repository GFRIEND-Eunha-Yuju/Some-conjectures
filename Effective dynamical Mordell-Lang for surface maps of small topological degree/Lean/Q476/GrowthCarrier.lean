import Q476.GrowthStructure

/-! A field on rational coordinate vectors. Realizations of the multiplication
    table are used only in proofs. Inversion searches for a rational vector. -/

namespace Q476.Growth.StructureTable

variable {r : ℕ} {t : StructureTable r}

@[ext]
structure Value (h : t.Valid) where
  val : Fin r → ℚ

variable {h : t.Valid}

instance : DecidableEq (Value h) := fun x y =>
  if hxy : x.val = y.val then isTrue (Value.ext hxy)
  else isFalse (fun eq => hxy (congrArg Value.val eq))

instance : Encodable (Value h) := Encodable.ofLeftInverse Value.val Value.mk (fun _ => rfl)
instance : Zero (Value h) := ⟨⟨0⟩⟩
instance : One (Value h) := ⟨⟨t.unit⟩⟩
instance : Add (Value h) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Neg (Value h) := ⟨fun x => ⟨-x.val⟩⟩
instance : Mul (Value h) := ⟨fun x y => ⟨t.mul x.val y.val⟩⟩

private theorem inverse_exists (x : Value h) (hx : x ≠ 0) :
    ∃ y : Fin r → ℚ, t.mul x.val y = t.unit := by
  obtain ⟨K, F, N, e, hu, hm⟩ := h
  let _ : Field K := F
  let _ : NumberField K := N
  have ne : e x.val ≠ 0 := fun hz => hx (Value.ext (e.injective (hz.trans (map_zero e).symm)))
  refine ⟨e.symm (e x.val)⁻¹, e.injective ?_⟩
  rw [hm, e.apply_symm_apply, mul_inv_cancel₀ ne, hu]

instance : Inv (Value h) :=
  ⟨fun x => if hx : x = 0 then 0 else ⟨Encodable.choose (inverse_exists x hx)⟩⟩

private theorem mul_inverse (x : Value h) (hx : x ≠ 0) : x * x⁻¹ = 1 := by
  have hi : x⁻¹ = (⟨Encodable.choose (inverse_exists x hx)⟩ : Value h) := dite_eq_right hx
  rw [hi]
  exact Value.ext (Encodable.choose_spec (inverse_exists x hx))

private theorem mul_laws (h : t.Valid) :
    (∀ x y z, t.mul (t.mul x y) z = t.mul x (t.mul y z)) ∧
    (∀ x y, t.mul x y = t.mul y x) ∧ (∀ x, t.mul t.unit x = x) ∧
    (∀ x, t.mul x t.unit = x) ∧ (∀ x, t.mul 0 x = 0) ∧ (∀ x, t.mul x 0 = 0) ∧
    (∀ x y z, t.mul x (y + z) = t.mul x y + t.mul x z) ∧
    (∀ x y z, t.mul (x + y) z = t.mul x z + t.mul y z) ∧
    (0 : Fin r → ℚ) ≠ t.unit := by
  obtain ⟨K, F, N, e, hu, hm⟩ := h
  let _ : Field K := F
  let _ : NumberField K := N
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    exact e.injective (by simp only [hm, mul_assoc])
  · intro x y
    exact e.injective (by simp only [hm, mul_comm])
  · intro x
    exact e.injective (by simp only [hm, hu, one_mul])
  · intro x
    exact e.injective (by simp only [hm, hu, mul_one])
  · intro x
    exact e.injective (by simp only [hm, map_zero, zero_mul])
  · intro x
    exact e.injective (by simp only [hm, map_zero, mul_zero])
  · intro x y z
    exact e.injective (by simp only [hm, map_add, mul_add])
  · intro x y z
    exact e.injective (by simp only [hm, map_add, add_mul])
  · intro heq
    exact zero_ne_one ((map_zero e).symm.trans ((congrArg e heq).trans hu))

instance : Field (Value h) where
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  inv := Inv.inv
  add_assoc x y z := Value.ext (add_assoc x.val y.val z.val)
  add_comm x y := Value.ext (add_comm x.val y.val)
  zero_add x := Value.ext (zero_add x.val)
  add_zero x := Value.ext (add_zero x.val)
  neg_add_cancel x := Value.ext (neg_add_cancel x.val)
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc x y z := Value.ext ((mul_laws h).1 x.val y.val z.val)
  mul_comm x y := Value.ext ((mul_laws h).2.1 x.val y.val)
  one_mul x := Value.ext ((mul_laws h).2.2.1 x.val)
  mul_one x := Value.ext ((mul_laws h).2.2.2.1 x.val)
  zero_mul x := Value.ext ((mul_laws h).2.2.2.2.1 x.val)
  mul_zero x := Value.ext ((mul_laws h).2.2.2.2.2.1 x.val)
  left_distrib x y z := Value.ext ((mul_laws h).2.2.2.2.2.2.1 x.val y.val z.val)
  right_distrib x y z := Value.ext ((mul_laws h).2.2.2.2.2.2.2.1 x.val y.val z.val)
  exists_pair_ne := ⟨0, 1, fun eq => (mul_laws h).2.2.2.2.2.2.2.2 (congrArg Value.val eq)⟩
  mul_inv_cancel := mul_inverse
  inv_zero := by
    change (if hx : (0 : Value h) = 0 then (0 : Value h) else
      ⟨Encodable.choose (inverse_exists (0 : Value h) hx)⟩) = 0
    rw [dite_eq_left rfl]
  nnqsmul := _
  qsmul := _

end Q476.Growth.StructureTable
