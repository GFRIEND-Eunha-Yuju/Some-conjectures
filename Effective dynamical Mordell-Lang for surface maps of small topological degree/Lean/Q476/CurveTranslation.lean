import Mathlib

/-!
# Doubling along a translation orbit

The height inequalities for the two morphisms are inputs. The index identities
and the passage to a common constant are proved here. For a multiplicative
orbit the points belong to a group, so zero and infinity are excluded.
-/

namespace Q476.CurveTranslation

theorem doubled_height_bounds {X : Type*} (h : X → ℝ) (orbit : ℕ → X)
    (even odd : X → X) (C₀ C₁ : ℝ)
    (even_index : ∀ n, even (orbit n) = orbit (2 * n))
    (odd_index : ∀ n, odd (orbit n) = orbit (2 * n + 1))
    (even_bound : ∀ z, 3 / 2 * h z - C₀ ≤ h (even z))
    (odd_bound : ∀ z, 3 / 2 * h z - C₁ ≤ h (odd z)) :
    ∀ n, 3 / 2 * h (orbit n) - max C₀ C₁ ≤ h (orbit (2 * n)) ∧
      3 / 2 * h (orbit n) - max C₀ C₁ ≤ h (orbit (2 * n + 1)) := by
  intro n
  constructor
  · rw [← even_index n]
    exact (sub_le_sub le_rfl (le_max_left C₀ C₁)).trans (even_bound (orbit n))
  · rw [← odd_index n]
    exact (sub_le_sub le_rfl (le_max_right C₀ C₁)).trans (odd_bound (orbit n))

section Multiplicative

variable {G : Type*} [CommGroup G]

theorem mul_even (z₀ α : G) (n : ℕ) :
    (z₀ * α ^ n) ^ 2 / z₀ = z₀ * α ^ (2 * n) := by
  rw [pow_two, two_mul n, pow_add, div_eq_mul_inv]
  calc
    _ = z₀ * (α ^ n * α ^ n) * (z₀ * z₀⁻¹) := by ac_rfl
    _ = _ := by rw [mul_inv_cancel, mul_one]

theorem mul_odd (z₀ α : G) (n : ℕ) :
    α * (z₀ * α ^ n) ^ 2 / z₀ = z₀ * α ^ (2 * n + 1) := by
  rw [mul_div_assoc, mul_even, pow_succ]
  ac_rfl

theorem mul_height_bounds (h : G → ℝ) (z₀ α : G) (C₀ C₁ : ℝ)
    (even : ∀ z, 3 / 2 * h z - C₀ ≤ h (z ^ 2 / z₀))
    (odd : ∀ z, 3 / 2 * h z - C₁ ≤ h (α * z ^ 2 / z₀)) :
    ∀ n : ℕ, 3 / 2 * h (z₀ * α ^ n) - max C₀ C₁ ≤ h (z₀ * α ^ (2 * n)) ∧
      3 / 2 * h (z₀ * α ^ n) - max C₀ C₁ ≤ h (z₀ * α ^ (2 * n + 1)) :=
  doubled_height_bounds h (fun n => z₀ * α ^ n) (fun z => z ^ 2 / z₀)
    (fun z => α * z ^ 2 / z₀) C₀ C₁ (mul_even z₀ α) (mul_odd z₀ α) even odd

end Multiplicative

section Additive

variable {G : Type*} [AddCommGroup G]

theorem add_even (Q₀ S : G) (n : ℕ) :
    (2 : ℕ) • (Q₀ + n • S) - Q₀ = Q₀ + (2 * n) • S := by
  rw [two_nsmul, two_mul n, add_nsmul]
  abel

theorem add_odd (Q₀ S : G) (n : ℕ) :
    (2 : ℕ) • (Q₀ + n • S) - Q₀ + S = Q₀ + (2 * n + 1) • S := by
  rw [add_even, add_nsmul, one_nsmul, add_assoc]

theorem add_height_bounds (h : G → ℝ) (Q₀ S : G) (C₀ C₁ : ℝ)
    (even : ∀ z, 3 / 2 * h z - C₀ ≤ h ((2 : ℕ) • z - Q₀))
    (odd : ∀ z, 3 / 2 * h z - C₁ ≤ h ((2 : ℕ) • z - Q₀ + S)) :
    ∀ n : ℕ, 3 / 2 * h (Q₀ + n • S) - max C₀ C₁ ≤ h (Q₀ + (2 * n) • S) ∧
      3 / 2 * h (Q₀ + n • S) - max C₀ C₁ ≤ h (Q₀ + (2 * n + 1) • S) :=
  doubled_height_bounds h (fun n => Q₀ + n • S) (fun z => (2 : ℕ) • z - Q₀)
    (fun z => (2 : ℕ) • z - Q₀ + S) C₀ C₁ (add_even Q₀ S) (add_odd Q₀ S) even odd

/-- The linear part has a period dividing twelve, as for an elliptic curve
automorphism in characteristic zero. The translation vector is the image of zero. -/
theorem affine_twelfth (u : G → G) (linear : G →+ G) (offset : G)
    (affine : ∀ z, u z = linear z + offset)
    {d : ℕ} (divides : d ∣ 12) (period : ∀ z, (linear : G → G)^[d] z = z) :
    ∀ z, u^[12] z = z + u^[12] 0 := by
  intro z
  have split : ∀ n : ℕ, u^[n] z = (linear : G → G)^[n] z + u^[n] 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', affine, affine, ih, map_add, add_assoc]
  have multiple : ∀ k : ℕ, (linear : G → G)^[d * k] z = z := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply, period, ih]
  obtain ⟨k, hk⟩ := divides
  rw [split, hk, multiple k]

/-- An entire residue class of the original orbit is a translation orbit. -/
theorem translation_residue (u : G → G) (shift : G) {period : ℕ}
    (translated : ∀ z, u^[period] z = z + shift) (z : G) (r n : ℕ) :
    u^[period * n + r] z = u^[r] z + n • shift := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm (period * n) period, Nat.add_assoc,
      Function.iterate_add_apply, translated, ih, add_nsmul, one_nsmul, add_assoc]

end Additive

end Q476.CurveTranslation
