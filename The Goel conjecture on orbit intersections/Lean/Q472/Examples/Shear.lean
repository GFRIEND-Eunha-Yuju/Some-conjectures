import Mathlib

/-!
The integer-linear part of the Skolem reduction in §6. Specialize the module
to `Fin d → ℤ` for a matrix instance. Realizing a free lattice in a power of
an elliptic curve by a point of infinite order is a separate geometric step.
-/

namespace Q472.Examples.Shear

variable {V : Type*} [AddCommGroup V] [Module ℤ V]

/-- Adjoin a doubling clock and one fixed coordinate. -/
def clock (A : Module.End ℤ V) : Module.End ℤ (V × ℤ × ℤ) where
  toFun p := (A p.1, p.2.1 + p.2.1, p.2.2)
  map_add' p q := by simp [add_left_comm, add_comm]
  map_smul' r p := by simp [mul_add]

/-- Add the observed linear form to the last coordinate. -/
def shear (ℓ : V →ₗ[ℤ] ℤ) : (V × ℤ × ℤ) ≃ₗ[ℤ] (V × ℤ × ℤ) where
  toFun p := (p.1, p.2.1, p.2.2 + ℓ p.1)
  invFun p := (p.1, p.2.1, p.2.2 - ℓ p.1)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by simp [add_assoc, add_left_comm, add_comm]
  map_smul' r p := by simp [mul_add]

/-- The second endomorphism uses the same clock in the sheared coordinates. -/
def conjugate (A : Module.End ℤ V) (ℓ : V →ₗ[ℤ] ℤ) :
    Module.End ℤ (V × ℤ × ℤ) :=
  (shear ℓ).toLinearMap.comp ((clock A).comp (shear ℓ).symm.toLinearMap)

theorem conjugate_pow (A : Module.End ℤ V) (ℓ : V →ₗ[ℤ] ℤ)
    (p : V × ℤ × ℤ) (m : ℕ) :
    (conjugate A ℓ ^ m) (shear ℓ p) = shear ℓ ((clock A ^ m) p) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply]
    change shear ℓ (clock A ((shear ℓ).symm (shear ℓ ((clock A ^ m) p)))) = _
    rw [LinearEquiv.symm_apply_apply]

theorem clock_pow (A : Module.End ℤ V) (x : V) (n : ℕ) :
    (clock A ^ n) (x, 1, 0) = ((A ^ n) x, (2 : ℤ) ^ n, 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ' A, Module.End.mul_apply,
      pow_succ' (2 : ℤ), two_mul]
    rfl

theorem conjugate_pow_start (A : Module.End ℤ V) (ℓ : V →ₗ[ℤ] ℤ) (x : V) (m : ℕ) :
    (conjugate A ℓ ^ m) (shear ℓ (x, 1, 0)) =
      ((A ^ m) x, (2 : ℤ) ^ m, ℓ ((A ^ m) x)) := by
  rw [conjugate_pow, clock_pow]
  change ((A ^ m) x, (2 : ℤ) ^ m, (0 : ℤ) + ℓ ((A ^ m) x)) = _
  rw [zero_add]

theorem clock_injective : Function.Injective (fun k : ℕ => (2 : ℤ) ^ k) := by
  have h : StrictMono (fun k : ℕ => (2 : ℤ) ^ k) := by
    apply strictMono_nat_of_lt_succ
    intro k
    change (2 : ℤ) ^ k < 2 ^ (k + 1)
    rw [pow_succ]
    have hp : 0 < (2 : ℤ) ^ k := by positivity
    linarith
  exact h.injective

/-- Equality of the two orbit points forces synchronized indices and exactly
one Skolem equation. The initial index zero is included. -/
theorem hit_iff (A : Module.End ℤ V) (ℓ : V →ₗ[ℤ] ℤ) (x : V) (n m : ℕ) :
    (clock A ^ n) (x, 1, 0) = (conjugate A ℓ ^ m) (shear ℓ (x, 1, 0)) ↔
      n = m ∧ ℓ ((A ^ n) x) = 0 := by
  rw [clock_pow, conjugate_pow_start]
  constructor
  · intro h
    have hnm : n = m :=
      clock_injective (congrArg (fun p : V × ℤ × ℤ => p.2.1) h)
    subst m
    exact ⟨rfl, (congrArg (fun p : V × ℤ × ℤ => p.2.2) h).symm⟩
  · rintro ⟨rfl, hz⟩
    rw [hz]

/-- The integer Skolem instance has a zero exactly when the two orbits meet. -/
theorem intersection_iff_skolem (A : Module.End ℤ V) (ℓ : V →ₗ[ℤ] ℤ) (x : V) :
    (∃ n m : ℕ, (clock A ^ n) (x, 1, 0) =
      (conjugate A ℓ ^ m) (shear ℓ (x, 1, 0))) ↔
    ∃ n : ℕ, ℓ ((A ^ n) x) = 0 := by
  constructor
  · rintro ⟨n, m, h⟩
    exact ⟨n, ((hit_iff A ℓ x n m).mp h).2⟩
  · rintro ⟨n, hz⟩
    exact ⟨n, n, (hit_iff A ℓ x n n).mpr ⟨rfl, hz⟩⟩

end Q472.Examples.Shear
