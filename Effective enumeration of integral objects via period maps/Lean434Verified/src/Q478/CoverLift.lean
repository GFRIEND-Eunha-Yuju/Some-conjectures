import Mathlib

namespace Q478.Cover

variable {G K n : Type*} [Group G] [Field K] [Fintype n] [DecidableEq n]
  (M : G →* (Matrix n n K)ˣ) (A : Subalgebra ℤ K)
  (entries : ∀ g i j, (M g).val i j ∈ A)

/-- Restrict coefficients before packaging the inverse. -/
def coefficientMatrix : G →* Matrix n n A where
  toFun g := Matrix.of fun i j => ⟨(M g).val i j, entries g i j⟩
  map_one' := by
    apply Matrix.ext
    intro i j
    apply Subtype.ext
    change (M 1).val i j = ((1 : Matrix n n A) i j : K)
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  map_mul' g h := by
    apply Matrix.ext
    intro i j
    have hinj : Function.Injective A.val := fun _ _ h => Subtype.ext h
    apply hinj
    rw [Matrix.mul_apply, map_sum]
    change (M (g * h)).val i j = _
    rw [map_mul, Units.val_mul, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    exact (map_mul A.val (⟨(M g).val i k, entries g i k⟩ : A)
      (⟨(M h).val k j, entries h k j⟩ : A)).symm

def liftRepresentation : G →* (Matrix n n A)ˣ where
  toFun g :=
    { val := coefficientMatrix M A entries g
      inv := coefficientMatrix M A entries g⁻¹
      val_inv := by rw [← map_mul, mul_inv_cancel, map_one]
      inv_val := by rw [← map_mul, inv_mul_cancel, map_one] }
  map_one' := Units.ext (map_one (coefficientMatrix M A entries))
  map_mul' g h := Units.ext (map_mul (coefficientMatrix M A entries) g h)

theorem liftRepresentation_entry (g : G) (i j : n) :
    (((liftRepresentation M A entries g).val i j) : K) = (M g).val i j := rfl

end Q478.Cover
