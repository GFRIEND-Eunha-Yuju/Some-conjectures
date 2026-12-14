import Mathlib

/-!
# Q472, §5. Affine orbits on arithmetic progressions

The geometric reduction supplies a group, an additive endomorphism and a
translation. Adjoining one integer coordinate gives an additive action.
The same construction works on a singleton by taking the stride to be zero.
-/

namespace Q472.Geometry.Affine

variable {F : Type*} [AddCommGroup F]

def step (φ : F →+ F) (t x : F) : F := φ x + t

def augment (φ : F →+ F) (t : F) : (F × ℤ) →+ (F × ℤ) where
  toFun z := (φ z.1 + z.2 • t, z.2)
  map_zero' := by
    change (φ 0 + (0 : ℤ) • t, (0 : ℤ)) = (0, 0)
    rw [map_zero, zero_smul, add_zero]
  map_add' z w := by
    apply Prod.ext
    · change φ (z.1 + w.1) + (z.2 + w.2) • t =
        (φ z.1 + z.2 • t) + (φ w.1 + w.2 • t)
      rw [map_add, add_smul, add_add_add_comm]
    · rfl

theorem augment_one (φ : F →+ F) (t x : F) :
    augment φ t (x, 1) = (step φ t x, 1) := by
  change (φ x + (1 : ℤ) • t, (1 : ℤ)) = (φ x + t, 1)
  rw [one_smul]

theorem iterate_augment (φ : F →+ F) (t x : F) (n : ℕ) :
    (augment φ t)^[n] (x, 1) = ((step φ t)^[n] x, 1) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, augment_one, ih, Function.iterate_succ_apply]

theorem iterate_eq_iff (φ ψ : F →+ F) (t u x y : F) (n m : ℕ) :
    (step φ t)^[n] x = (step ψ u)^[m] y ↔
      (augment φ t)^[n] (x, 1) = (augment ψ u)^[m] (y, 1) := by
  rw [iterate_augment, iterate_augment]
  constructor
  · intro h
    rw [h]
  · intro h
    exact congrArg Prod.fst h

/-- One step on a progression is an additive endomorphism of the same group. -/
def branch (φ : F →+ F) (t : F) (stride : ℕ) : (F × ℤ) →+ (F × ℤ) where
  toFun := (augment φ t)^[stride]
  map_zero' := by
    induction stride with
    | zero => rfl
    | succ stride ih => rw [Function.iterate_succ_apply, map_zero, ih]
  map_add' z w := by
    induction stride generalizing z w with
    | zero => rfl
    | succ stride ih =>
      rw [Function.iterate_succ_apply, map_add, ih,
        Function.iterate_succ_apply, Function.iterate_succ_apply]

theorem branch_apply (φ : F →+ F) (t x : F) (offset stride : ℕ) :
    branch φ t stride ((step φ t)^[offset] x, 1) =
      ((step φ t)^[offset + stride] x, 1) := by
  change (augment φ t)^[stride] ((step φ t)^[offset] x, 1) = _
  rw [iterate_augment, Nat.add_comm offset stride, Function.iterate_add_apply]

/-- The index on the original orbit is retained, including at stride zero. -/
theorem iterate_branch (φ : F →+ F) (t x : F) (offset stride n : ℕ) :
    (branch φ t stride)^[n] ((step φ t)^[offset] x, 1) =
      ((step φ t)^[offset + stride * n] x, 1) := by
  induction n generalizing offset with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, branch_apply, ih, Nat.mul_succ,
      Nat.add_assoc, Nat.add_comm stride (stride * n)]

end Q472.Geometry.Affine
